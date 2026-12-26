#!/usr/bin/env python3
"""Is our description of Arm right, and does the compiled code do what it should on something that isn't ours?

Compares what Lean says with two programs that other people wrote: the QEMU emulator (qemu-aarch64, in the package qemu-user), and
LLVM's assembler, llvm-mc. First one instruction at a time, then each compiled function from the call to the return. This samples. It proves nothing about the
cases it didn't try. And one rule of real chips isn't in this emulator: that the stack pointer has to be a multiple of 16 for a load or a store. Our description is
stricter there.

Usage: lake env lean --run scripts/CasesArm.lean | scripts/compare_arm.py
"""
import atexit
import collections
import os
import random
import re
import socket
import struct
import subprocess
import sys
import tempfile
import time

from functions import BLOCKS, SIZE, check, check_heap

cases, words, codes, heap_codes = [], [], {}, {}
for line in sys.stdin:
    kind, *parts = line.rstrip("\n").split(";")
    if kind == "step":
        cases.append((parts[0], int(parts[1]), *([int(n) for n in p.split()] for p in parts[2:])))
    elif kind == "word":
        words.append((int(parts[0]), parts[1]))
    elif kind in ("code", "heap"):
        (codes if kind == "code" else heap_codes)[parts[0]] = [int(n) for n in parts[1].split()], bytes(int(n) for n in parts[2].split())
if len(cases) < 1000 or not (words and codes and heap_codes):
    sys.exit("The cases from Lean are missing.")
random.seed(1)

# What the emulator gets: all the single instructions, read-only pages for each compiled function, and some memory. `DATA` and `CODE` are the same places as in
# CasesArm.lean. There's nothing right below the stack.
PAGE = 0x1000
DATA, DATA_SIZE, STACK, STACK_SIZE, READ_ONLY, CODE = 0x200000, 0x10000, 0x300000, 3 * PAGE, 0x400000, 0x10000000
# Where the emulator puts address 0 in its own memory.
BASE = 0x100000000000
SINGLE = b"".join(word.to_bytes(4, "little") for _, word, *_ in cases)
if any(before[0] != CODE + 4 * i for i, (_, _, before, *_) in enumerate(cases)):
    sys.exit("The single instructions aren't where they should be.")
PLACE, functions = {}, b""
for name, (_, code) in {**codes, **heap_codes}.items():
    PLACE[name] = READ_ONLY + len(functions)
    functions += code.ljust(-(-(len(code) + 1) // PAGE) * PAGE, b"\0")
BACK = READ_ONLY + len(functions)
functions += bytes(PAGE)


def program():
    """An Arm program in Linux's format, with nothing in it but those pages."""
    parts = [(DATA, 6, bytes(DATA_SIZE)), (STACK, 6, bytes(STACK_SIZE)), (READ_ONLY, 5, functions), (CODE, 5, SINGLE.ljust(-(-len(SINGLE) // PAGE) * PAGE, b"\0")),
             (BLOCKS, 6, bytes(SIZE))]
    out = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1, CODE, 64, 0, 0, 64, 56, len(parts), 0, 0, 0)
    at = PAGE
    for address, may, data in parts:
        out += struct.pack("<IIQQQQQQ", 1, may, at, address, address, len(data), len(data), PAGE)
        at += len(data)
    return out.ljust(PAGE, b"\0") + b"".join(data for _, _, data in parts)


class Emulator:
    """QEMU, driven the way a debugger does it. Its memory is read and written from outside, through Linux."""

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

    def get(self):
        *x, sp, pc, flags = struct.unpack("<33QI", bytes.fromhex(self.ask("g"))[:268])
        return x, sp, pc, flags

    def go(self, how):
        """`s` is one instruction, and `c` goes on until it stops. Anything that goes wrong, like storing where there's no memory, comes back as a signal other than 5."""
        return self.ask(how)[1:3] == "05"


emulator = Emulator()
# The flags N, Z, C and V are the highest four bits.
put = lambda core: (core[6:], core[1], core[0], sum(f << b for f, b in zip(core[2:6], (31, 30, 29, 28))))

# One instruction at a time, from a random state. All of the memory has to be what we say, not only the bytes that are stored.
memory = {DATA: bytearray(random.randbytes(DATA_SIZE))}
emulator.write(DATA, memory[DATA])
kinds = collections.Counter()
for text, word, before, after, (spot,), there, then in cases:
    emulator.set(*put(before))
    if there:
        memory[DATA][spot - DATA:spot - DATA + len(there)] = bytes(there)
        emulator.write(spot, bytes(there))
        memory[DATA][spot - DATA:spot - DATA + len(then)] = bytes(then)
    if not emulator.go("s"):
        sys.exit(f"The emulator can't follow '{text}'.")
    x, sp, pc, flags = emulator.get()
    if (x, sp, pc, flags >> 28 << 28) != put(after):
        sys.exit(f"The emulator disagrees about '{text}' from {before}: Lean says {after}, and the emulator {(pc, sp, flags >> 28, x)}.")
    if emulator.read(DATA, DATA_SIZE) != memory[DATA]:
        sys.exit(f"The emulator disagrees about memory after '{text}'.")
    kind = text.split()[0] if "sp, sp" not in text else "sub sp" if text.startswith("sub") else "add sp"
    # LLVM has names of its own for some that have number 31 in them.
    kinds["orr" if kind == "mov" and "#" not in text else {"neg": "sub", "mneg": "msub"}.get(kind, kind)] += 1
if len(kinds) != 26:
    sys.exit("Not every instruction was tried.")
print(f"{len(cases)} single instructions ({', '.join(f'{n} {k}' for k, n in kinds.items())}): the emulator agrees.")


# Which instruction is it? Every word that our decoder accepts has to be the same instruction for LLVM, and the other way around.
def hexes(w):
    return ",".join(f"{b:#04x}" for b in w.to_bytes(4, "little"))


OURS = (r"(add|sub) x\w+, x\w+, x\w+|(neg|cmp) x\w+, x\w+|ret( x\w+)?|(strb|ldrb) w\w+, \[(x\d+|sp)(, #\d+)?\]|(str|ldr) x\w+, \[(x\d+|sp)(, #\d+)?\]|"
        r"movk x\w+, #\d+, lsl #16|uxtb w\w+, w\w+|(b|bl|b\.ne|b\.hs) #-?\d+|(add|sub) sp, sp, #\d+|mov sp, sp|"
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

# Whole functions. The emulator stops when it comes to the place to go back to.
memory = {BLOCKS: bytearray(random.randbytes(SIZE)), STACK: bytearray(random.randbytes(STACK_SIZE))}
emulator.ok(f"Z0,{BACK:x},4")


def call(name, stack, code, *args):
    """Call the code the way any program would, and come back with the first two registers. It has to leave alone what isn't its own. The registers without an argument have
    anything in them."""
    # Often there's just as much room as the function says it needs, and not a byte more.
    if stack % 16 != 0 or stack > STACK_SIZE:
        sys.exit(f"{name} needs {stack} bytes of stack, and this script can't give it that.")
    sp = STACK + random.choice([stack, random.randrange(stack, STACK_SIZE + 1, 16)])
    for place, data in memory.items():
        emulator.write(place, data)
    before = [n % 2**64 for n in args] + [random.getrandbits(64) for _ in range(30 - len(args))] + [BACK]
    emulator.set(before, sp, PLACE[name], random.getrandbits(4) << 28)
    if not emulator.go("c"):
        sys.exit(f"{name} did something that isn't allowed.")
    after, sp_after, pc, _ = emulator.get()
    if pc != BACK or sp_after != sp or after[18:30] != before[18:30]:
        sys.exit(f"{name} didn't come back the way it should.")
    # What it left on its own part of the stack is anybody's guess. The rest is checked later.
    memory[STACK][sp - stack - STACK:sp - STACK] = emulator.read(sp - stack, stack)
    return after[0], after[1]


def same_memory(name):
    if any(emulator.read(place, len(data)) != data for place, data in memory.items()):
        sys.exit(f"{name} left something in memory that shouldn't be there.")


check(codes, {"polynomialTwice"}, call, memory[BLOCKS], same_memory, "in the emulator")
check_heap(heap_codes, call, memory[BLOCKS], lambda: emulator.read(BLOCKS, SIZE), same_memory, "in the emulator")
