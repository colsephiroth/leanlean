#!/usr/bin/env python3
"""Is our description of Arm right, and does the compiled code do what it should on something that isn't ours?

On an Arm computer with Linux, it compares what Lean says with the chip of that very computer. Anywhere else, it uses a program that other people wrote: the QEMU
emulator (qemu-aarch64, in the package qemu-user). First one instruction at a time, then each compiled function from the call to the return. And it asks LLVM's
assembler, llvm-mc, whether it reads the same bytes as the same instruction. This samples. It proves nothing about the cases it didn't try. And one rule of real
chips isn't in this emulator: that the stack pointer has to be a multiple of 16 for a load or a store. Our description is stricter there.

Usage: lake env lean --run scripts/CasesArm.lean | scripts/compare_arm.py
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

from functions import (BLOCKS, SIZE, TOWER, TOWER_SIZE, WHOLE, WHOLE_SIZE, check, check_algebra, check_fresh, check_handed, check_heap, check_kept, check_making, check_refs, check_rows, check_values,
                       read_made)

cases, words, codes, heap_codes, value_codes, row_codes, make_codes, ref_codes, hand_codes, new_codes, algebra, formulas, kept_codes, kept = [], [], {}, {}, {}, {}, {}, {}, {}, {}, {}, [], {}, []
for line in sys.stdin:
    kind, *parts = line.rstrip("\n").split(";")
    if kind == "step":
        cases.append((parts[0], int(parts[1]), *([int(n) for n in p.split()] for p in parts[2:])))
    elif kind == "word":
        words.append((int(parts[0]), parts[1]))
    elif kind in ("code", "heap", "value", "row", "make", "refs", "hand"):
        {"code": codes, "heap": heap_codes, "value": value_codes, "row": row_codes, "make": make_codes, "refs": ref_codes, "hand": hand_codes}[kind][parts[0]] = [int(n) for n in parts[1].split()], bytes(int(n) for n in parts[2].split())
    elif kind == "algebra":
        algebra[parts[0]] = int(parts[1]), bytes(int(n) for n in parts[2].split())
    elif kind == "formula":
        formulas.append(tuple(map(read_made, parts)))
    elif kind == "own":
        kept_codes[parts[0]] = [int(n) for n in parts[1].split()], bytes(int(n) for n in parts[2].split())
    elif kind == "kept":
        kept.append(tuple(map(json.loads, line.rstrip("\n").split(";", 1)[1].split(";;"))))
    elif kind == "new":
        new_codes[parts[0]] = [int(n) for n in parts[1].split()], *(bytes(int(n) for n in p.split()) for p in parts[2:])
if len(cases) < 1000 or not (words and codes and heap_codes):
    sys.exit("The cases from Lean are missing.")
random.seed(1)

# What gets loaded: all the single instructions, read-only pages for each compiled function, and some memory. `DATA` and `CODE` are the same places as in
# CasesArm.lean. There's nothing right below the stack.
PAGE = 0x1000
DATA, DATA_SIZE, STACK, STACK_SIZE, READ_ONLY, CODE = 0x200000, 0x10000, 0x300000, 3 * PAGE, 0x400000, 0x10000000
# Where the emulator puts address 0 in its own memory.
BASE = 0x100000000000
SINGLE = b"".join(word.to_bytes(4, "little") for _, word, *_ in cases)
if any(before[0] != CODE + 4 * i for i, (_, _, before, *_) in enumerate(cases)):
    sys.exit("The single instructions aren't where they should be.")
PLACE, functions = {}, b""
for name, (_, code) in {**codes, **heap_codes, **value_codes, **row_codes, **{"Making." + n: c for n, c in make_codes.items()}, **ref_codes, **hand_codes, **{n: (s, c + b) for n, (s, c, b) in new_codes.items()}, **algebra, **kept_codes}.items():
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

    def go(self, how):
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

    def go(self, how):
        """The same two ways as in the emulator. None of our instructions should change anything about floating point."""
        self.ptrace(9 if how == "s" else 7)
        fine = self.stopped()
        if self.registers(2, 528) != self.rest:
            sys.exit("Something about floating point changed.")
        return fine

    def name(self):
        said = dict(re.findall(r"^(.+?): +(.+)$", subprocess.run(["lscpu"], capture_output=True, text=True, env={**os.environ, "LC_ALL": "C"}).stdout, re.M))
        return f"{said.get('Vendor ID', 'unknown')} {said.get('Model name', 'unknown')}"


# The program needs Linux to have pages of the usual size. Some Arm computers have bigger ones, and get the emulator.
real = platform.system() == "Linux" and platform.machine() == "aarch64" and os.sysconf("SC_PAGE_SIZE") == PAGE
machine = Chip() if real else Emulator()
# The flags N, Z, C and V are the highest four bits.
put = lambda core: (core[6:], core[1], core[0], sum(f << b for f, b in zip(core[2:6], (31, 30, 29, 28))))

# One instruction at a time, from a random state. All of the memory has to be what we say, not only the bytes that are stored.
memory = {DATA: bytearray(random.randbytes(DATA_SIZE))}
machine.write(DATA, memory[DATA])
kinds = collections.Counter()
for text, word, before, after, (spot,), there, then in cases:
    machine.set(*put(before))
    if there:
        memory[DATA][spot - DATA:spot - DATA + len(there)] = bytes(there)
        machine.write(spot, bytes(there))
        memory[DATA][spot - DATA:spot - DATA + len(then)] = bytes(then)
    if not machine.go("s"):
        sys.exit(f"{machine.it.capitalize()} can't follow '{text}'.")
    x, sp, pc, flags = machine.get()
    if (x, sp, pc, flags >> 28 << 28) != put(after):
        sys.exit(f"{machine.it.capitalize()} disagrees about '{text}' from {before}: Lean says {after}, and {machine.it} {(pc, sp, flags >> 28, x)}.")
    if machine.read(DATA, DATA_SIZE) != memory[DATA]:
        sys.exit(f"{machine.it.capitalize()} disagrees about memory after '{text}'.")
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

# Our description gives a load or a store no meaning if it uses a stack pointer that isn't a multiple of 16. What does the chip do then?
if real:
    tried = refused = 0
    for text, _, before, *_ in cases:
        for more in range(1, 16) if "[sp" in text else ():
            x, sp, pc, flags = put(before)
            machine.set(x, sp + more, pc, flags)
            fine, (*now, flags_now) = machine.go("s"), machine.get()
            tried += 1
            refused += not fine and machine.signal == signal.SIGBUS and (*now, flags_now >> 28 << 28) == (x, sp + more, pc, flags) and machine.read(DATA, DATA_SIZE) == memory[DATA]
            machine.write(DATA, memory[DATA])
    print(f"{tried} loads and stores with a stack pointer that isn't a multiple of 16: the chip refuses {refused} of them, without changing anything.")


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
    anything in them."""
    # Often there's just as much room as the function says it needs, and not a byte more.
    if stack % 16 != 0 or stack > size:
        sys.exit(f"{name} needs {stack} bytes of stack, and this script can't give it that.")
    sp = at_ + random.choice([stack, random.randrange(stack, size + 1, 16)])
    for place, data in memory.items():
        machine.write(place, data)
    before = [n % 2**64 for n in args] + [random.getrandbits(64) for _ in range(30 - len(args))] + [BACK]
    machine.set(before, sp, PLACE[name], random.getrandbits(4) << 28)
    if not machine.go("c"):
        sys.exit(f"{name} did something that isn't allowed.")
    after, sp_after, pc, _ = machine.get()
    if pc != BACK or sp_after != sp or after[18:30] != before[18:30]:
        sys.exit(f"{name} didn't come back the way it should.")
    # What it left on its own part of the stack is anybody's guess. The rest is checked later.
    memory[at_][sp - stack - at_:sp - at_] = machine.read(sp - stack, stack)
    return after[0], after[1]


def same_memory(name):
    if any(machine.read(place, len(data)) != data for place, data in memory.items()):
        sys.exit(f"{name} left something in memory that shouldn't be there.")


check(codes, {"polynomialTwice"}, call, memory[BLOCKS], same_memory, machine.on)
check_heap(heap_codes, call, memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
check_values(value_codes, call, memory[BLOCKS], same_memory, machine.on)
check_rows(row_codes, call, memory[BLOCKS], same_memory, machine.on)
check_making({"Making." + n: c for n, c in make_codes.items()}, call, memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
check_refs(ref_codes, call, memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
# All the functions are in memory at once here, so the ones to hand over are there already.
check_handed(hand_codes, call, lambda name, code, others: (code, {n: PLACE["Handed." + n] for n in others}), memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
check_fresh(new_codes, call, lambda name, code, block, calling: (code, calling, PLACE[name] + len(code) + len(block)), memory[BLOCKS], lambda: machine.read(BLOCKS, SIZE), same_memory, machine.on)
memory = {WHOLE: bytearray(random.randbytes(WHOLE_SIZE)), TOWER: bytearray(random.randbytes(TOWER_SIZE))}
for name, (stack, code) in algebra.items():
    check_algebra(name, stack, code, formulas, functools.partial(call, at_=TOWER, size=TOWER_SIZE), memory[WHOLE], lambda: machine.read(WHOLE, WHOLE_SIZE), same_memory, machine.on)
check_kept(kept_codes, kept, functools.partial(call, at_=TOWER, size=TOWER_SIZE), memory[WHOLE], lambda: machine.read(WHOLE, WHOLE_SIZE), same_memory, machine.on)
