#!/usr/bin/env python3
"""Is our description of Arm right, and does the compiled code do what it should on something that isn't ours?

Compares what Lean says with two programs that other people wrote: the QEMU emulator (qemu-aarch64, in the package qemu-user), and
LLVM's assembler, llvm-mc. This samples. It proves nothing about the cases it didn't try.

Usage: lake env lean --run scripts/CasesArm.lean | scripts/compare_arm.py
"""
import atexit
import random
import re
import socket
import struct
import subprocess
import sys
import tempfile
import time

steps, words, codes = [], [], {}
for line in sys.stdin:
    kind, *rest = line.split()
    if kind == "step":
        steps.append([int(n) for n in rest])
    elif kind == "word":
        words.append((int(rest[0]), rest[1:]))
    elif kind == "code":
        codes[rest[0]] = bytes(int(n) for n in rest[1:])
if not (steps and words and set(codes) == {"double", "good", "four", "first", "sumOfThree", "swapTwo", "countUp", "lendsThenWrites",
                                                 "addEight", "byteAt"}):
    sys.exit("The cases from Lean are missing.")
random.seed(1)

# What the emulator gets: all the single instructions, a read-only page for each compiled function, and some memory.
CODE, READ_ONLY, DATA, PAGE = 0x10000, 0x400000, 0x200000, 0x1000
SIZE = 3 * PAGE
SINGLE = bytearray(4 * 4096)
for case in steps:
    SINGLE[case[1] - CODE:case[1] - CODE + 4] = case[0].to_bytes(4, "little")
PLACE = {name: READ_ONLY + i * PAGE for i, name in enumerate(codes)}


def program():
    """An Arm program in Linux's format, with nothing in it but those pages."""
    parts = [(CODE, 5, bytes(SINGLE)), (DATA, 6, bytes(SIZE))] + [(PLACE[n], 5, c.ljust(PAGE, b"\0")) for n, c in codes.items()]
    out = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01", 2, 183, 1, CODE, 64, 0, 0, 64, 56, len(parts), 0, 0, 0)
    at = PAGE
    for address, may, data in parts:
        out += struct.pack("<IIQQQQQQ", 1, may, at, address, address, len(data), len(data), PAGE)
        at += len(data)
    return out.ljust(PAGE, b"\0") + b"".join(data for _, _, data in parts)


class Emulator:
    """QEMU, driven one instruction at a time, the way a debugger does it."""

    def __init__(self):
        self.dir = tempfile.TemporaryDirectory()
        path = self.dir.name + "/program"
        with open(path, "wb") as f:
            f.write(program())
        subprocess.run(["chmod", "+x", path], check=True)
        self.qemu = subprocess.Popen(["qemu-aarch64", "-g", self.dir.name + "/socket", path])
        atexit.register(self.qemu.kill)
        self.socket = socket.socket(socket.AF_UNIX)
        for _ in range(200):
            try:
                self.socket.connect(self.dir.name + "/socket")
                break
            except OSError:
                if self.qemu.poll() is not None:
                    sys.exit("The emulator didn't start.")
                time.sleep(0.05)
        self.input = self.socket.makefile("rb")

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
        for i in range(0, len(data), 1024):
            part = data[i:i + 1024]
            self.ok(f"M{address + i:x},{len(part):x}:{part.hex()}")

    def read(self, address, size):
        return b"".join(bytes.fromhex(self.ask(f"m{address + i:x},{min(1024, size - i):x}")) for i in range(0, size, 1024))

    def set(self, x, sp, pc, flags):
        self.ok("G" + struct.pack("<33QI", *x, sp, pc, flags).hex())

    def get(self):
        *x, sp, pc, flags = struct.unpack("<33QI", bytes.fromhex(self.ask("g"))[:268])
        return x, sp, pc, flags

    def step(self):
        """One instruction. Anything that goes wrong, like storing where there's no memory, comes back as a signal other than 5."""
        return self.ask("s")[1:3] == "05"


emulator = Emulator()
SP = 0x1230
memory = bytearray(random.randbytes(SIZE))
emulator.write(DATA, memory)

# One instruction at a time, from a random state. All of the memory has to be what we say, not only the byte that's stored.
stored = loaded = 0
for case in steps:
    word, pc, before, pc_after, after, place, byte, byte_after = case[0], case[1], case[2:33], case[33], case[34:65], *case[65:]
    flags = random.getrandbits(4) << 28
    emulator.set(before, SP, pc, flags)
    if place:
        memory[place - DATA] = byte
        emulator.write(place, bytes([byte]))
    if not emulator.step():
        sys.exit(f"The emulator can't follow {word:#010x}.")
    if place:
        memory[place - DATA] = byte_after
        load = word >> 22 & 1
        stored, loaded = stored + 1 - load, loaded + load
    x, sp, now, flags_after = emulator.get()
    if x != after or now != pc_after or sp != SP or flags_after >> 28 != flags >> 28:
        sys.exit(f"The emulator disagrees about {word:#010x}.")
    if emulator.read(DATA, SIZE) != memory:
        sys.exit(f"The emulator disagrees about memory after {word:#010x}.")
print(f"{len(steps)} single instructions, {stored} of them stores and {loaded} loads: the emulator agrees.")
if not (stored and loaded):
    sys.exit("Nothing was loaded or stored.")


# Which instruction is it? Every word that our decoder accepts has to be the same instruction for LLVM, and the other way around.
def name(r, zero="xzr"):
    return zero if r == "31" else f"{zero[0]}{r}"


def hexes(w):
    return ",".join(f"{b:#04x}" for b in w.to_bytes(4, "little"))


def spelled(o):
    """The way LLVM writes an instruction that our decoder found."""
    kind, *a = o
    if kind == "add":
        return "add " + ", ".join(map(name, a))
    if kind == "ret":
        return "ret" if a == ["30"] else f"ret {name(a[0])}"
    if kind == "mov":
        return f"mov {name(a[0])}, #{a[1]}"
    return f"{kind} {name(a[0], 'wzr')}, [{name(a[1], 'xsp')[a[1] == '31':]}{'' if a[2] == '0' else f', #{a[2]}'}]"


OURS = r"add x\w+, x\w+, x\w+|ret( x\w+)?|(strb|ldrb) w\w+, \[(x\d+|sp)(, #\d+)?\]"
ours = {hexes(w): (w, o) for w, o in words}
listing = subprocess.run(["llvm-mc", "-triple=aarch64", "-disassemble", "-show-encoding"], capture_output=True, text=True,
                         input="\n".join(e.replace(",", " ") for e in ours)).stdout
theirs = {m[2]: " ".join(m[1].split()) for m in re.finditer(r"^\t(.+?)\s*// encoding: \[(.+)\]$", listing, re.M)}
known = {}
for e, (w, o) in ours.items():
    text = theirs.get(e, "")
    if o[0] == "none":
        # `mov` is also what LLVM calls some other instructions, so for that one, look at the bits that say which it is.
        if re.fullmatch(OURS, text) or text.startswith("mov ") and w >> 21 == 0b11010010100:
            sys.exit(f"LLVM reads {e} as '{text}', and our decoder doesn't know it.")
        continue
    known[o[0]] = known.get(o[0], 0) + 1
    if text != spelled(o):
        sys.exit(f"Our decoder reads {e} as '{spelled(o)}', and LLVM as '{text}'.")
if len(known) < 5:
    sys.exit("Not every instruction was tried.")
print(f"{len(ours)} words, {sum(known.values())} of them instructions we know: LLVM agrees.")


def call(code, x, limit=100):
    """Call the code the way any program would, and come back with the first registers. It has to leave alone what isn't its own."""
    back = CODE + len(SINGLE) - 4
    before = x + [random.getrandbits(64) for _ in range(30 - len(x))] + [back]
    emulator.set(before, SP, PLACE[code], 0)
    for _ in range(limit):
        if not emulator.step():
            sys.exit(f"{code} did something that isn't allowed.")
        after, sp, pc, _ = emulator.get()
        if pc == back:
            if after[18:] != before[18:] or sp != SP:
                sys.exit(f"{code} changed a register that belongs to the caller.")
            return after
    sys.exit(f"{code} doesn't come back.")


tried = [0, 1, 21, 2**63 - 1, 2**63, 2**64 - 1] + [random.getrandbits(64) for _ in range(2000)]
for x in tried:
    if call("double", [x])[0] != 2 * x % 2**64:
        sys.exit(f"double({x}) went wrong in the emulator.")
print(f"double, {len(codes['double'])} bytes: right for all {len(tried)} numbers tried.")

for _ in range(500):
    xs = [random.choice([0, 1, 2**64 - 1, random.getrandbits(64)]) for _ in range(8)]
    if call("addEight", xs)[0] != sum(xs) % 2**64:
        sys.exit(f"addEight({xs}) went wrong in the emulator.")
print(f"addEight, {len(codes['addEight'])} bytes: right 500 times.")

# Blocks of any size at any place, often right up against the end of memory. For each function: how long the block has to be, the answer in x0
# (or nothing if it gives back the block), and which bytes it changes. All the other memory has to stay as it was.
BLOCKS = {
    "good": (1, None, lambda b: {0: 7}),
    "four": (5001, None, lambda b: {0: 7, 1: 8, 4095: 9, 5000: 10}),
    "first": (1, lambda b: b[0], lambda b: {}),
    "sumOfThree": (3, lambda b: b[0] + b[1] + b[2], lambda b: {}),
    "swapTwo": (2, None, lambda b: {0: b[1], 1: b[0]}),
    "byteAt": (1, lambda b, i: b[i], lambda b, i: {}),
    "countUp": (1, None, lambda b: {0: (b[0] + 1) % 256}),
    "lendsThenWrites": (3, None, lambda b: {0: (b[0] + b[2]) % 256}),
}
for code, (least, answer, changes) in BLOCKS.items():
    tries = 1000
    for i in range(tries):
        size = random.choice([least, random.randint(least, SIZE)])
        place = random.choice([0, SIZE - size, random.randint(0, SIZE - size)])
        memory = bytearray(random.randbytes(SIZE))
        emulator.write(DATA, memory)
        block = bytes(memory[place:place + size])
        # `byteAt` also gets a place in the block.
        more = [random.randrange(size)] if code == "byteAt" else []
        after = call(code, [size, DATA + place, *more])
        for k, v in changes(block, *more).items():
            memory[place + k] = v
        right = after[:2] == [size, DATA + place] if answer is None else after[0] == answer(block, *more)
        if not right or emulator.read(DATA, SIZE) != memory:
            sys.exit(f"{code} went wrong in the emulator, for {size} bytes at {place}.")
    print(f"{code}, {len(codes[code])} bytes ({codes[code].hex(' ')}): right for all {tries} blocks tried.")
