#!/usr/bin/env python3
"""Is our description of Arm right, and does the machine code of `double` really double?

Compares what Lean says with two programs that other people wrote: the Unicorn emulator, which comes from QEMU
(pip install unicorn), and LLVM's assembler, llvm-mc. This samples. It proves nothing about the cases it didn't try.

Usage: lake env lean --run scripts/Cases.lean | scripts/compare.py
"""
import random
import re
import subprocess
import sys

from unicorn import UC_ARCH_ARM64, UC_MODE_ARM, Uc, UcError
from unicorn import arm64_const as reg

X = [getattr(reg, f"UC_ARM64_REG_X{i}") for i in range(31)]
PC = reg.UC_ARM64_REG_PC
SP = reg.UC_ARM64_REG_SP
FLAGS = reg.UC_ARM64_REG_NZCV
PAGE = 0x10000

steps, words, double = [], [], None
for line in sys.stdin:
    kind, *rest = line.split()
    if kind == "step":
        steps.append([int(n) for n in rest])
    elif kind == "word":
        words.append((int(rest[0]), rest[1:]))
    elif kind == "double":
        double = bytes(int(n) for n in rest)
if not (steps and words and double):
    sys.exit("The cases from Lean are missing.")

# One instruction at a time, from a random state. Hardly any memory exists, so touching anything else is an error.
for case in steps:
    uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)  # a new one each time, because it remembers code that it has seen
    uc.mem_map(PAGE, 0x2000)
    word, pc, before, pc_after, after = case[0], case[1], case[2:33], case[33], case[34:]
    uc.mem_write(pc, word.to_bytes(4, "little"))
    for r, v in zip(X, before):
        uc.reg_write(r, v)
    uc.reg_write(SP, 0x1230)
    flags = random.getrandbits(4) << 28
    uc.reg_write(FLAGS, flags)
    # A `ret` goes far away. The emulator looks ahead from there, so there has to be some memory.
    n = (word >> 5) & 31
    far = ((0 if n == 31 else before[n]) & ~0xFFF) if word >> 25 == 0x6B else None
    if far is not None:
        uc.mem_map(far, 0x2000)
    try:
        uc.emu_start(pc, 2**64 - 1, count=1)
    except UcError as e:
        sys.exit(f"The emulator can't follow {word:#010x}: {e}.")
    real = [uc.reg_read(r) for r in X]
    if real != after or uc.reg_read(PC) != pc_after or uc.reg_read(SP) != 0x1230 or uc.reg_read(FLAGS) != flags:
        sys.exit(f"The emulator disagrees about {word:#010x}.")
print(f"{len(steps)} single instructions: the emulator agrees.")


# Which instruction is it? Every word that our decoder accepts has to be the same instruction for LLVM, and the other way around.
def name(r):
    return "xzr" if r == "31" else f"x{r}"


def hexes(w):
    return ",".join(f"{b:#04x}" for b in w.to_bytes(4, "little"))


ours = {hexes(w): o for w, o in words}
listing = subprocess.run(["llvm-mc", "-triple=aarch64", "-disassemble", "-show-encoding"], capture_output=True, text=True,
                         input="\n".join(e.replace(",", " ") for e in ours)).stdout
theirs = {m[2]: " ".join(m[1].split()) for m in re.finditer(r"^\t(.+?)\s*// encoding: \[(.+)\]$", listing, re.M)}
known = 0
for e, o in ours.items():
    text = theirs.get(e, "")
    if o[0] == "none":
        if re.fullmatch(r"add x\w+, x\w+, x\w+|ret( x\w+)?", text):
            sys.exit(f"LLVM reads {e} as '{text}', and our decoder doesn't know it.")
        continue
    known += 1
    want = "add " + ", ".join(map(name, o[1:])) if o[0] == "add" else "ret" if o[1] == "30" else f"ret {name(o[1])}"
    if text != want:
        sys.exit(f"Our decoder reads {e} as '{want}', and LLVM as '{text}'.")
print(f"{len(ours)} words, {known} of them instructions we know: LLVM agrees.")

# The bytes of `double`, called the way any program would. The page is read-only, and nothing else exists.
uc = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
uc.mem_map(PAGE, 0x1000, 5)
uc.mem_write(PAGE, double)
BACK = PAGE + 0x800
tried = [0, 1, 21, 2**63 - 1, 2**63, 2**64 - 1] + [random.getrandbits(64) for _ in range(10000)]
for x in tried:
    before = [x] + [random.getrandbits(64) for _ in range(29)] + [BACK]
    for r, v in zip(X, before):
        uc.reg_write(r, v)
    uc.emu_start(PAGE, BACK, count=100)
    if uc.reg_read(PC) != BACK or uc.reg_read(X[0]) != 2 * x % 2**64 or [uc.reg_read(r) for r in X[18:]] != before[18:]:
        sys.exit(f"double({x}) went wrong in the emulator.")
print(f"double, {len(double)} bytes ({double.hex(' ')}): right for all {len(tried)} numbers tried.")
