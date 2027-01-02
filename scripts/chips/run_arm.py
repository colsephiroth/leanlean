#!/usr/bin/env python3
"""Does the compiled code do what it should on an Arm chip, or on something else that isn't ours?

On an Arm computer with Linux, it runs each compiled function on the chip of that very computer, and anywhere else in the QEMU emulator (qemu-aarch64, in the package qemu-user). It calls each one with many different values, and
looks at everything afterwards: the answer, memory, and the registers that it has to leave alone. What the answer should be stands in `functions.py`, written once more by hand. `compare_arm.py` compares the single instructions.

This samples. It proves nothing about the values it didn't try. What ran before and hasn't changed since doesn't run again if `check.py` says where that's written down: `before.py`.

Usage: lake env lean --run scripts/chips/CasesArm.lean | scripts/chips/run_arm.py
"""
import random
import sys

from before import Before
from functions import BLOCKS, C_ON_POINTS, KINDS, ONLY_X86, SIZE, TOWER, TOWER_SIZE, WHOLE, WHOLE_SIZE
from machine_arm import PAGE, machine as start, which
from others import same_numbers
from running import FILES, read_cases, run

given = read_cases()
same_numbers(given.seed)

# What gets loaded: read-only pages for each compiled function, and some memory. There's nothing right below the stack.
STACK, STACK_SIZE, READ_ONLY = 0x300000, 3 * PAGE, 0x400000
PLACE, functions = {}, b""
for name, code in [(name, b"".join(code)) for kind in KINDS for name, (_, *code) in given.found[kind].items()]:
    if name in PLACE:
        sys.exit(f"Two functions are called {name}.")
    PLACE[name] = READ_ONLY + len(functions)
    functions += code.ljust(-(-(len(code) + 1) // PAGE) * PAGE, b"\0")
BACK = READ_ONLY + len(functions)
functions += bytes(PAGE)
machine = start(READ_ONLY, [(STACK, 6, bytes(STACK_SIZE)), (READ_ONLY, 5, functions), (BLOCKS, 6, bytes(SIZE)), (WHOLE, 6, bytes(WHOLE_SIZE)), (TOWER, 6, bytes(TOWER_SIZE))], READ_ONLY, C_ON_POINTS)

# What should be in memory right now.
memory = {}
# It stops when it comes to the place to go back to.
machine.stop_at(BACK)


def call(name, stack, code, *args, at_=STACK, size=STACK_SIZE):
    """Call the code the way any program would, and come back with the first two registers. It has to leave alone what isn't its own. The registers without an argument have
    anything in them. The numbers that don't fit in registers are on the stack, and the stack pointer is at the first one."""
    # Often there's just as much room as the function says it needs, and not a byte more.
    more = args[8:]
    if stack % 16 != 0 or stack + 8 * len(more) > size:
        sys.exit(f"{name} needs {stack} bytes of stack, and this script can't give it that.")
    sp = at_ + random.choice([stack, random.randrange(stack, size - 8 * len(more) + 1, 16)])
    memory[at_][sp - at_:sp - at_ + 8 * len(more)] = b"".join((n % 2**64).to_bytes(8, "little") for n in more)
    for place, data in memory.items():
        machine.write(place, data)
    before = [n % 2**64 for n in args[:8]] + [random.getrandbits(64) for _ in range(30 - len(args[:8]))] + [BACK]
    machine.set(before, sp, PLACE[name], random.getrandbits(4) << 28)
    if not machine.go("c", name):
        sys.exit(f"{name} did something that isn't allowed.")
    after, sp_after, pc, _ = machine.get()
    if pc != BACK or sp_after != sp or after[18:30] != before[18:30]:
        sys.exit(f"{name} didn't come back the way it should.")
    # What it left on its own part of the stack is anybody's guess, and where the numbers were too. The rest is checked later.
    memory[at_][sp - stack - at_:sp - at_ + 8 * len(more)] = machine.read(sp - stack, stack + 8 * len(more))
    return after[0], after[1]


def same_memory(name):
    if any(machine.read(place, len(data)) != data for place, data in memory.items()):
        sys.exit(f"{name} left something in memory that shouldn't be there.")


def memory_at(*places):
    """Fresh memory there. For the ones with blocks of the usual size, the stack is the usual one too."""
    global memory
    if len(places) == 1:
        places += (STACK, STACK_SIZE),
    memory = {place: bytearray(random.randbytes(size)) for place, size in places}
    return memory[places[0][0]]


def beside(name, code, others):
    """All the functions are in memory at once here, so the ones to hand over are there already. `check_handed` leaves out the front of their names."""
    return code, {name: PLACE[name], **{n: PLACE[n if n in PLACE else "Handed." + n] for n in others}}


def beside_new(pieces):
    return {n: (code, PLACE[n] + len(code) + len(block)) for n, code, block in pieces}


run(given, Before("Arm", ["run_arm.py", "machine_arm.py", *FILES], which()), ONLY_X86, call, beside, beside_new, memory_at, same_memory, machine.read, machine.on)
