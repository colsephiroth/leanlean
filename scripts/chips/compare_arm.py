#!/usr/bin/env python3
"""Is our description of Arm right, and does the compiled code do what it should on something that isn't ours?

On an Arm computer with Linux, it compares what Lean says with the chip of that very computer. Anywhere else, it uses a program that other people wrote: the QEMU
emulator (qemu-aarch64, in the package qemu-user). First one instruction at a time, then each compiled function from the call to the return. And it asks LLVM's
assembler, llvm-mc, whether it reads the same bytes as the same instruction.

It also gets some descriptions of single instructions that are wrong on purpose, from WrongArm.lean. The chip has to disagree with every one of them. So if a comparison leaves something out, or if no case
gets there, it stops here.

This samples. It proves nothing about the cases it didn't try. And one rule of real chips isn't in this emulator: that the stack pointer has to be a multiple of 16 for a load or a store. Only a real chip
can say if our description is right about that.

Usage: lake env lean --run scripts/chips/CasesArm.lean | scripts/chips/compare_arm.py
"""
import atexit
import collections
import ctypes
import functools
import json
import os
import platform
import random
import re
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time

from functions import (BLOCKS, C_ON_POINTS, KINDS, ONLY_X86, SIZE, TOWER, TOWER_SIZE, WHOLE, WHOLE_SIZE, check, check_acting, check_algebra, check_defaults, check_fresh, check_handed, check_heap, check_inside, check_kept, check_making, check_refs, check_rows, check_tall, check_values,
                       read_function, read_made)
from others import same_numbers

cases, planted, words, ended, found, formulas, lean, tries, inside = [], [], [], False, {k: {} for k in KINDS}, [], [], [], []
seed = None
for line in sys.stdin:
    kind, *parts = line.rstrip("\n").split(";")
    if kind == "step":
        cases.append((parts[0], int(parts[1]), *([int(n) for n in p.split()] for p in parts[2:])))
    elif kind == "wrong":
        planted.append((parts[0], (parts[1], int(parts[2]), *([int(n) for n in p.split()] for p in parts[3:]))))
    elif kind == "end":
        ended = True
    elif kind == "seed":
        seed = parts[0]
    elif kind == "word":
        words.append((int(parts[0]), parts[1]))
    elif kind == "formula":
        formulas.append(tuple(map(read_made, parts)))
    elif kind == "try":
        tries.append(tuple(map(json.loads, line.rstrip("\n").split(";", 1)[1].split(";;"))))
    elif kind == "lean":
        lean.append(parts)
    elif kind == "inside":
        inside.append(parts)
    else:
        read_function(kind, parts, found)
if not (cases and planted and words and found["code"] and found["heap"] and ended and seed):
    sys.exit("Some of the cases from Lean are missing.")
same_numbers(seed)

# What gets loaded: all the single instructions, read-only pages for each compiled function, and some memory. `DATA` and `CODE` are the same places as in
# CasesArm.lean. There's nothing right below the stack.
PAGE = 0x1000
DATA, DATA_SIZE, STACK, STACK_SIZE, READ_ONLY, CODE = 0x200000, 0x10000, 0x300000, 3 * PAGE, 0x400000, 0x10000000
# Where the emulator puts address 0 in its own memory.
BASE = 0x100000000000
# Each of them has eight bytes, because some begin at an address that isn't a multiple of 4.
SINGLE = b"".join(bytes(before[0] % 4) + word.to_bytes(4, "little") + bytes(4 - before[0] % 4) for _, word, before, *_ in cases)
if any(before[0] // 4 * 4 != CODE + 8 * i for i, (_, _, before, *_) in enumerate(cases)):
    sys.exit("The single instructions aren't where they should be.")
PLACE, functions = {}, b""
for name, code in [(name, b"".join(code)) for kind in KINDS for name, (_, *code) in found[kind].items()]:
    if name in PLACE:
        sys.exit(f"Two functions are called {name}.")
    PLACE[name] = READ_ONLY + len(functions)
    functions += code.ljust(-(-(len(code) + 1) // PAGE) * PAGE, b"\0")
BACK = READ_ONLY + len(functions)
functions += bytes(PAGE)


def program():
    """An Arm program in Linux's format, with nothing in it but those pages."""
    parts = [(DATA, 6, bytes(DATA_SIZE)), (STACK, 6, bytes(STACK_SIZE)), (READ_ONLY, 5, functions), (CODE, 5, SINGLE.ljust(-(-len(SINGLE) // PAGE) * PAGE, b"\0")),
             (BLOCKS, 6, bytes(SIZE)), (WHOLE, 6, bytes(WHOLE_SIZE)), (TOWER, 6, bytes(TOWER_SIZE))]
    out = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1, CODE, 64, 0, 0, 64, 56, len(parts), 0, 0, 0)
    at = PAGE
    for address, may, data in parts:
        out += struct.pack("<IIQQQQQQ", 1, may, at, address, address, len(data), len(data), PAGE)
        at += len(data)
    return out.ljust(PAGE, b"\0") + b"".join(data for _, _, data in parts)


class Emulator:
    """QEMU, driven the way a debugger does it. Its memory is read and written from outside, through Linux."""
    it, on = "the emulator", "in the emulator"

    def __init__(self):
        self.dir = tempfile.TemporaryDirectory()
        path = self.dir.name + "/program"
        with open(path, "wb") as f:
            f.write(program())
        os.chmod(path, 0o700)
        self.qemu = subprocess.Popen(["qemu-aarch64", "-B", hex(BASE), "-g", self.dir.name + "/socket", path])
        atexit.register(self.qemu.kill)
        self.socket = socket.socket(socket.AF_UNIX)
        self.socket.settimeout(20)
        for _ in range(200):
            try:
                self.socket.connect(self.dir.name + "/socket")
                break
            except OSError:
                if self.qemu.poll() is not None:
                    sys.exit("The emulator didn't start.")
                time.sleep(0.05)
        self.input = self.socket.makefile("rb")
        self.memory = os.open(f"/proc/{self.qemu.pid}/mem", os.O_RDWR)
        if self.ask(f"m{READ_ONLY:x},40") != self.read(READ_ONLY, 64).hex() or self.read(READ_ONLY, 64) != functions[:64]:
            sys.exit("The emulator's memory isn't where it should be.")

    def ask(self, text):
        self.socket.sendall(b"$%s#%02x" % (text.encode(), sum(text.encode()) % 256))
        while self.input.read(1) != b"$":
            pass
        answer = b""
        while (c := self.input.read(1)) != b"#":
            answer += c
        self.input.read(2)
        self.socket.sendall(b"+")
        return answer.decode()

    def ok(self, text):
        if self.ask(text) != "OK":
            sys.exit(f"The emulator didn't take {text[:20]}.")

    def write(self, address, data):
        os.pwrite(self.memory, data, BASE + address)

    def read(self, address, size):
        return os.pread(self.memory, size, BASE + address)

    def set(self, x, sp, pc, flags):
        self.ok("G" + struct.pack("<33QI", *x, sp, pc, flags).hex())

    def stop_at(self, address):
        self.ok(f"Z0,{address:x},4")

    def get(self):
        *x, sp, pc, flags = struct.unpack("<33QI", bytes.fromhex(self.ask("g"))[:268])
        return x, sp, pc, flags

    def go(self, how, name=None):
        """`s` is one instruction, and `c` goes on until it stops. Anything that goes wrong, like storing where there's no memory, comes back as a signal other than 5."""
        return self.ask(how)[1:3] == "05"


class Chip:
    """The chip of this computer. It runs the same program, and Linux lets us stop it, set all of its registers and look at everything again."""
    it, on = "the chip", "on this chip"

    def __init__(self):
        self.libc = ctypes.CDLL(None, use_errno=True)
        self.libc.ptrace.restype = ctypes.c_long
        self.libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
        with tempfile.TemporaryDirectory() as dir_:
            path = dir_ + "/program"
            with open(path, "wb") as f:
                f.write(program())
            os.chmod(path, 0o700)
            self.pid = os.fork()
            if self.pid == 0:
                try:
                    self.ptrace(0)  # Let the other process control this one, from the first instruction of the program on.
                    os.execv(path, [path])
                finally:
                    os._exit(1)
            if not self.stopped():
                sys.exit("The test program didn't start.")
        atexit.register(os.kill, self.pid, signal.SIGKILL)
        self.memory = os.open(f"/proc/{self.pid}/mem", os.O_RDWR)
        self.rest, (*_, self.state) = self.registers(2, 528), struct.unpack("<34Q", self.registers(1, 272))
        if self.read(READ_ONLY, len(functions)) != functions:
            sys.exit("The test program's memory isn't where it should be.")

    def ptrace(self, what, which=None, data=None):
        if self.libc.ptrace(what, getattr(self, "pid", 0), which, data) != 0:
            sys.exit("The test program can't be controlled: " + os.strerror(ctypes.get_errno()))

    def stopped(self):
        """Wait until it stops, and say if that's because of a step or a `brk`, and nothing went wrong."""
        status = os.waitpid(self.pid, 0)[1]
        if not os.WIFSTOPPED(status):
            sys.exit("The test program is gone.")
        self.signal = os.WSTOPSIG(status)
        return self.signal == signal.SIGTRAP

    def registers(self, which, size, new=None):
        """Linux's set 1 has the normal registers, and set 2 has everything about floating point."""
        data = ctypes.create_string_buffer(new, size) if new else ctypes.create_string_buffer(size)
        where = (ctypes.c_uint64 * 2)(ctypes.addressof(data), size)
        self.ptrace(0x4205 if new else 0x4204, which, where)
        if where[1] != size:
            sys.exit("Linux has other registers than this script knows.")
        return data.raw

    def write(self, address, data):
        os.pwrite(self.memory, data, address)

    def read(self, address, size):
        return os.pread(self.memory, size, address)

    def set(self, x, sp, pc, flags):
        self.registers(1, 272, struct.pack("<34Q", *x, sp, pc, self.state & ~(15 << 28) | flags))

    def stop_at(self, address):
        self.write(address, 0xd4200000.to_bytes(4, "little"))  # brk #0

    def get(self):
        *x, sp, pc, flags = struct.unpack("<34Q", self.registers(1, 272))
        return x, sp, pc, flags

    def go(self, how, name=None):
        """The same two ways as in the emulator. None of our instructions should change anything about floating point. C may: every register but the lower halves of the ones from 8 to 15, and the notes about what
        happened in a calculation, which come right behind the 32 registers. It has to leave the setting behind those alone."""
        self.ptrace(9 if how == "s" else 7)
        fine = self.stopped()
        now = self.registers(2, 528)
        if now != self.rest:
            own = [*(range(16 * r, 16 * r + 8) for r in range(8, 16)), range(516, 520)]
            if name not in C_ON_POINTS or any(now[r.start:r.stop] != self.rest[r.start:r.stop] for r in own):
                sys.exit("Something about floating point changed.")
            self.registers(2, 528, self.rest)
        return fine

    def name(self):
        said = dict(re.findall(r"^(.+?): +(.+)$", subprocess.run(["lscpu"], capture_output=True, text=True, env={**os.environ, "LC_ALL": "C"}).stdout, re.M))
        return f"{said.get('Vendor ID', 'unknown')} {said.get('Model name', 'unknown')}"


# The program needs Linux to have pages of the usual size. Some Arm computers have bigger ones, and get the emulator.
real = platform.system() == "Linux" and platform.machine() == "aarch64" and os.sysconf("SC_PAGE_SIZE") == PAGE
machine = Chip() if real else Emulator()
# The flags N, Z, C and V are the highest four bits.
put = lambda core: (core[6:], core[1], core[0], sum(f << b for f, b in zip(core[2:6], (31, 30, 29, 28))))

# What Lean has in memory where nobody put anything else. It looks different everywhere.
filled = bytes((a * a // 7 + 3 * a) % 251 for a in range(DATA, DATA + DATA_SIZE))
OTHER = bytes(255 - b for b in range(256))


def step(state, data):
    """One instruction, with this in memory. Says if it went well, and gives back all the registers and which boxes changed."""
    machine.write(DATA, data)
    machine.set(*state)
    fine = machine.go("s")
    x, sp, pc, flags = machine.get()
    now = machine.read(DATA, DATA_SIZE)
    return fine, (x, sp, pc, flags >> 28 << 28), {DATA + i: b for i, (a, b) in enumerate(zip(data, now)) if a != b} if now != data else {}


def crooked(case):
    """Does it use an address that a real chip refuses? That's one from a stack pointer that isn't a multiple of 16, or the address of the instruction itself if it isn't a multiple of 4."""
    text, _, before, *_ = case
    return before[0] % 4 != 0 or "[sp" in text and before[1] % 16 != 0


def own(case):
    """Has the core written to the instruction itself?"""
    return any(case[2][0] <= a < case[2][0] + 4 for a in case[3])


def disagrees(case):
    """What's wrong with what Lean says about one instruction, if anything is."""
    text, word, before, wrote, (spot,), there, after, changes, wrote_after = case
    if own(case):
        return after and "nobody promises what a core does with bytes that it has just written, and Lean says something"
    data = filled[:spot - DATA] + bytes(there) + filled[spot - DATA + len(there):]
    fine, now, changed = step(put(before), data)
    if not after:
        # The chip has to refuse it too, and change nothing.
        return "Lean says that it has no meaning, and it works" if fine or now != put(before) or changed or real and machine.signal != signal.SIGBUS else None
    if not fine:
        return f"{machine.it} can't follow"
    if now != put(after):
        return f"Lean says {put(after)}, and {machine.it} {now}"
    if changed != dict(zip(changes[::2], changes[1::2])):
        return f"Lean says that memory changes like this: {changes}, and {machine.it} changes {changed}"
    # A box counts as written to if the same byte was there before, too. So look once more, with another byte in every box. That's for the instructions that seem to write something, and for some of the others.
    others = step(put(before), data.translate(OTHER))[2] if changed or wrote_after != wrote or random.random() < 0.1 else {}
    if set(wrote_after) != set(wrote) | set(changed) | set(others):
        return f"Lean says that it has written to {wrote_after} now, and {machine.it} has written to {[*changed, *others]}"
    return None


# One instruction at a time, from a random state. The emulator doesn't refuse what a real chip refuses, so there those cases are left out.
kinds, refused = collections.Counter(), 0
for case in cases:
    text = case[0]
    if real or not crooked(case):
        if wrong := disagrees(case):
            sys.exit(f"'{text}' from {case[2]}: {wrong}.")
        refused += crooked(case) and not own(case)
    kind = text.split()[0]
    # LLVM has names of its own for some that have number 31 in them, and for the ones that move bits.
    if kind in ("ubfx", "ubfiz") or kind in ("lsl", "lsr") and "#" in text:
        kind = "ubfm"
    elif kind in ("add", "sub", "cmp") and "#" in text:
        kind += " number"
    elif kind == "mov" and "#" not in text:
        kind = "add number" if "sp" in text else "orr"
    kinds[{"neg": "sub", "mneg": "msub"}.get(kind, kind)] += 1
if len(kinds) != 28:
    sys.exit("Not every instruction was tried.")
print(f"{len(cases)} single instructions ({', '.join(f'{n} {k}' for k, n in kinds.items())}): {machine.it} agrees{f' ({machine.name()})' if real else ''}.")
if real:
    if not refused:
        sys.exit("No case has an address that the chip refuses.")
    print(f"{refused} of them are at an address that isn't a multiple of 4, or use a stack pointer that isn't a multiple of 16. The chip refuses all of those, without changing anything.")

# If somebody described the chip like this, would it be noticed?
tried = [(what, case) for what, case in planted if real or not crooked(case)]
for what, case in tried:
    if not disagrees(case):
        sys.exit(f"This is wrong on purpose, and nobody notices: {what}. The case is '{case[0]}' from {case[2]}.")
print(f"{len(tried)} descriptions that are wrong on purpose: {machine.it} disagrees with every one of them.{'' if real else f' For {len(planted) - len(tried)} more it takes a real chip.'}")


# Which instruction is it? Every word that our decoder accepts has to be the same instruction for LLVM, and the other way around.
def hexes(w):
    return ",".join(f"{b:#04x}" for b in w.to_bytes(4, "little"))


OURS = (r"(add|sub) x\w+, x\w+, x\w+|(neg|cmp) x\w+, x\w+|ret( x\w+)?|(strb|ldrb) w\w+, \[(x\d+|sp)(, #\d+)?\]|(str|ldr) x\w+, \[(x\d+|sp)(, #\d+)?\]|"
        r"movk x\w+, #\d+, lsl #16|uxtb w\w+, w\w+|(b|bl|b\.ne|b\.hs) #-?\d+|(add|sub) (x\w+|sp), (x\w+|sp), #\d+|cmp (x\w+|sp), #\d+|mov (x\w+|sp), sp|mov sp, x\w+|(lsl|lsr) x\w+, x\w+, #\d+|(ubfx|ubfiz) x\w+, x\w+, #\d+, #\d+|"
        r"(mul|mneg|udiv|and|orr|eor|lsl|lsr) x\w+, x\w+, x\w+|msub x\w+, x\w+, x\w+, x\w+|(mvn|mov) x\w+, x\w+")
ours = {hexes(w): (w, text) for w, text in words + [(c[1], c[0]) for c in cases]}
listing = subprocess.run(["llvm-mc", "-triple=aarch64", "-disassemble", "-show-encoding"], capture_output=True, text=True,
                         input="\n".join(e.replace(",", " ") for e in ours)).stdout
theirs = {m[2]: " ".join(m[1].split()) for m in re.finditer(r"^\t(.+?)\s*// encoding: \[(.+)\]$", listing, re.M)}
known = 0
for e, (w, text) in ours.items():
    other = theirs.get(e, "")
    if text:
        known += 1
        if other != text:
            sys.exit(f"Our decoder reads {e} as '{text}', and LLVM as '{other}'.")
    # `mov` is also what LLVM calls some other instructions, so for that one, look at the bits that say which it is.
    elif re.fullmatch(OURS, other) or other.startswith("mov ") and w >> 21 == 0b11010010100:
        sys.exit(f"LLVM reads {e} as '{other}', and our decoder doesn't know it.")
print(f"{len(ours)} words, {known} of them instructions we know: LLVM agrees.")

# Whole functions. It stops when it comes to the place to go back to.
memory = {BLOCKS: bytearray(random.randbytes(SIZE)), STACK: bytearray(random.randbytes(STACK_SIZE))}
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


check(found["code"], ONLY_X86, call, memory[BLOCKS], same_memory, machine.on)
check_heap(found["heap"], ONLY_X86, call, memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
check_values(found["value"], ONLY_X86, call, memory[BLOCKS], same_memory, machine.on)
check_defaults(lean)
check_rows(found["row"], ONLY_X86, call, memory[BLOCKS], same_memory, machine.on)
check_making(found["make"], ONLY_X86, call, memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
check_inside(inside)
check_refs(found["refs"], ONLY_X86, call, memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
# All the functions are in memory at once here, so the ones to hand over are there already.
check_handed(found["hand"], ONLY_X86, call, lambda name, code, others: (code, {n: PLACE["Handed." + n] for n in others}), memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
check_acting(found["act"], ONLY_X86, call, lambda name, code, others: (code, PLACE), memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
check_fresh(found["new"], found["hand"], ONLY_X86, call, lambda pieces: {n: (code, PLACE[n] + len(code) + len(block)) for n, code, block in pieces}, memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
memory = {WHOLE: bytearray(random.randbytes(WHOLE_SIZE)), TOWER: bytearray(random.randbytes(TOWER_SIZE))}
check_algebra(found["algebra"], formulas, functools.partial(call, at_=TOWER, size=TOWER_SIZE), memory[WHOLE], lambda: machine.read(WHOLE, WHOLE_SIZE), same_memory, machine.on)
check_kept(found["kept"], tries, functools.partial(call, at_=TOWER, size=TOWER_SIZE), memory[WHOLE], lambda: machine.read(WHOLE, WHOLE_SIZE), same_memory, machine.on)
check_tall(found["code"], functools.partial(call, at_=TOWER, size=TOWER_SIZE), same_memory, machine.on)
