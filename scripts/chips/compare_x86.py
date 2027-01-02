#!/usr/bin/env python3
"""Does the compiled code do what it should on a real x86-64 chip?

It puts each compiled function in the memory of another process, calls it with many different values, and looks at everything afterwards: the answer, memory, and the registers that it has to leave alone. What the answer should be
stands in `functions.py`, written once more by hand. `steps_x86.py` compares the single instructions.

This samples. It proves nothing about the values it didn't try. What ran before and hasn't changed since doesn't run again if `check.py` says where that's written down: `before.py`.

Usage: lake env lean --run scripts/chips/CasesX86.lean | scripts/chips/compare_x86.py      (on Linux, on an Intel or AMD chip)
"""
import ctypes
import os
import random
import signal
import sys

from before import Before, computer
from functions import BLOCKS, C_ON_POINTS, ONLY_ARM, SIZE, TOWER, TOWER_SIZE, WHOLE, WHOLE_SIZE
from others import same_numbers, write_code
from process_x86 import CHIP, DIRECTION, GET, GO, LINUX, POINTS, READ_RUN, READ_WRITE, SET, SET_REST, SETTING, libc, other_process, ptrace, rest
from running import FILES, read_cases, run

PAGE = 4096
# Some pages of code, blocks of up to three pages, and a stack.
FUNCTION, FUNCTION_SIZE, STACK, STACK_SIZE = 0x40000, 32 * PAGE, 0x730000000000, 3 * PAGE

given = read_cases()
same_numbers(given.seed)
pid = other_process([(FUNCTION, FUNCTION_SIZE, READ_RUN), *((place, size, READ_WRITE) for place, size in ((STACK, STACK_SIZE), (BLOCKS, SIZE), (WHOLE, WHOLE_SIZE), (TOWER, TOWER_SIZE)))])
regs = (ctypes.c_ulonglong * len(LINUX))()
ptrace(GET, pid, regs)
base = dict(zip(LINUX, regs), orig_rax=2**64 - 1)
rest_before = rest(pid)
box = os.open(f"/proc/{pid}/mem", os.O_RDWR)


# The functions run at full speed. The place to go back to has an instruction that stops the process.
PASSED = "rdi rsi rdx rcx r8 r9".split()
THEIRS = "rbx rbp r12 r13 r14 r15".split()
BACK = FUNCTION + FUNCTION_SIZE - 1
# What should be in memory right now.
memory = {}


def go(name, state):
    """Run until it stops, and come back with the registers."""
    regs[:] = [state[n] for n in LINUX]
    ptrace(SET, pid, regs)
    ptrace(GO, pid)
    status = os.waitpid(pid, 0)[1]
    if not os.WIFSTOPPED(status) or os.WSTOPSIG(status) != signal.SIGTRAP:
        sys.exit(f"{name} did something that isn't allowed.")
    ptrace(GET, pid, regs)
    return dict(zip(LINUX, regs))


# C that works with the registers for numbers with a point. Any function may leave something else in them, but our own only work in them to calculate with such a number, so nothing else here may.
ANY_POINTS = {"upperHalf"} | C_ON_POINTS
CALCULATES = {"Making." + n for n in ("scaled", "meanOf", "tooLarge", "spread", "Place.moved", "weighed", "asFloats", "belowToo", "average", "readAs", "wordLengths")} | C_ON_POINTS


def leaves_rest(name, points):
    """Is everything else in the chip as it was? One of ours that calculates may leave something in the first two registers for numbers with a point, and in its setting the chip writes down what happened on the way."""
    now, want = rest(pid), bytearray(points)
    if name in ANY_POINTS:
        want[POINTS:POINTS + 256] = now[POINTS:POINTS + 256]
    if name in CALCULATES or name.startswith(("Points.", "Point.", "Float.")) or name.endswith(".toFloat"):
        want[SETTING] = want[SETTING] & ~63 | now[SETTING] & 63
        want[POINTS:POINTS + 32] = now[POINTS:POINTS + 32]
    if now == rest_before:
        return True
    ptrace(SET_REST, pid, rest_before)
    return now == bytes(want)


def call(name, stack, code, *args, at_=STACK, size=STACK_SIZE):
    """Call the code the way any program on Linux does. It has to leave alone what isn't its own. The registers without an argument have anything in them. The numbers that don't fit in registers are on the stack, right
    above the place to go back to."""
    if len(code) >= FUNCTION_SIZE:
        sys.exit(f"{name} is longer than this script expects.")
    write_code(libc, pid, box, code.ljust(FUNCTION_SIZE - 1, b"\xcc") + b"\xcc", FUNCTION)
    # Below the stack there's nothing. Often there's just as much room as the function says it needs, and not a byte more. A function starts with the
    # stack pointer at 8 more than a multiple of 16.
    more = args[len(PASSED):]
    if stack + 16 + 8 * len(more) > size:
        sys.exit(f"{name} needs {stack} bytes of stack, and this script can't give it that.")
    lowest = (at_ + stack + 7) // 16 * 16 + 8
    sp = random.choice([lowest, lowest + 16 * random.randrange((at_ + size - 8 * len(more) - lowest) // 16)])
    memory[at_][sp - at_:sp - at_ + 8 + 8 * len(more)] = b"".join((n % 2**64).to_bytes(8, "little") for n in [BACK, *more])
    for place, data in memory.items():
        os.pwrite(box, data, place)
    before = dict({**base, **{r: random.getrandbits(64) for r in CHIP}, **dict(zip(PASSED, args))}, rsp=sp, pc=FUNCTION)
    points = rest_before
    if name in ANY_POINTS or name.startswith("Float."):
        points = points[:POINTS] + random.randbytes(256) + points[POINTS + 256:]
        ptrace(SET_REST, pid, points)
    after = go(name, before)
    if after["pc"] != BACK + 1 or after["rsp"] != sp + 8 or any(after[r] != before[r] for r in THEIRS):
        sys.exit(f"{name} didn't come back the way it should.")
    if after["flags"] & DIRECTION != before["flags"] & DIRECTION or not leaves_rest(name, points):
        sys.exit(f"{name} changed something else.")
    # What it left on its own part of the stack is anybody's guess, and where the numbers were too. The rest is checked later.
    memory[at_][sp - stack - at_:sp - at_] = os.pread(box, stack, sp - stack)
    memory[at_][sp + 8 - at_:sp + 8 + 8 * len(more) - at_] = os.pread(box, 8 * len(more), sp + 8)
    return after["rax"], after["rdx"]


def beside(name, code, others):
    """The same code with some other functions behind it, in any order and with some bytes in between, and where each of them starts."""
    places = {name: FUNCTION}
    for n, c in random.sample(list(others.items()), len(others)):
        code += b"\xcc" * random.randrange(20)
        places[n] = FUNCTION + len(code)
        code += c
    if len(code) >= FUNCTION_SIZE:
        sys.exit(f"There's no room for {name} and the functions that it gets.")
    return code, places


def before_new(pieces):
    """The code of a few functions, each one alone in front, and behind it the code of the new functions that all of them make. For each, also where that ends."""
    n = max(len(code) for _, code, _ in pieces) + random.randrange(20)
    behind, ends = b"", {}
    for name, _, block in pieces:
        behind += b"\xcc" * random.randrange(20) + block
        ends[name] = FUNCTION + n + len(behind)
    if n + len(behind) >= FUNCTION_SIZE:
        sys.exit(f"There's no room for {pieces[0][0]} and the functions that it makes.")
    return {name: (code.ljust(n, b"\xcc") + behind, ends[name]) for name, code, _ in pieces}


def same_memory(name):
    if any(os.pread(box, len(data), place) != data for place, data in memory.items()):
        sys.exit(f"{name} left something in memory that shouldn't be there.")


def memory_at(*places):
    """Fresh memory there. For the ones with blocks of the usual size, the stack is the usual one too."""
    global memory
    if len(places) == 1:
        places += (STACK, STACK_SIZE),
    memory = {place: bytearray(random.randbytes(size)) for place, size in places}
    return memory[places[0][0]]


run(given, Before("Intel", ["compare_x86.py", "process_x86.py", *FILES], computer()), ONLY_ARM, call, beside, before_new, memory_at, same_memory, lambda place, size: os.pread(box, size, place), "on this chip")
os.kill(pid, signal.SIGKILL)
