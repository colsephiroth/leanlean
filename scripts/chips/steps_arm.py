#!/usr/bin/env python3
"""Is our description of Arm right?

On an Arm computer with Linux, it compares what Lean says with the chip of that very computer. Anywhere else, it uses a program that other people wrote: the QEMU emulator (qemu-aarch64, in the package qemu-user). One
instruction at a time, and it looks at everything again after each. And it asks LLVM's assembler, llvm-mc, whether it reads the same bytes as the same instruction.

It also gets some descriptions of single instructions that are wrong on purpose, from WrongArm.lean. The chip has to disagree with every one of them. So if a comparison leaves something out, or if no case
gets there, it stops here.

This samples. It proves nothing about the cases it didn't try. And one rule of real chips isn't in this emulator: that the stack pointer has to be a multiple of 16 for a load or a store. Only a real chip
can say if our description is right about that. `compare_arm.py` runs the compiled functions.

Usage: lake env lean --run scripts/chips/StepsArm.lean | scripts/chips/steps_arm.py
"""
import collections
import random
import re
import signal
import subprocess
import sys

from machine_arm import PAGE, REAL as real, machine as start
from others import same_numbers

cases, planted, words, ended, seed = [], [], [], False, None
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
if not (cases and planted and words and ended and seed):
    sys.exit("Some of the cases from Lean are missing.")
same_numbers(seed)

# What gets loaded: all the single instructions, and some memory. These are the same places as in StepsArm.lean.
DATA, DATA_SIZE, CODE = 0x200000, 0x10000, 0x10000000
# Each of them has eight bytes, because some begin at an address that isn't a multiple of 4.
SINGLE = b"".join(bytes(before[0] % 4) + word.to_bytes(4, "little") + bytes(4 - before[0] % 4) for _, word, before, *_ in cases)
if any(before[0] // 4 * 4 != CODE + 8 * i for i, (_, _, before, *_) in enumerate(cases)):
    sys.exit("The single instructions aren't where they should be.")
machine = start(CODE, [(DATA, 6, bytes(DATA_SIZE)), (CODE, 5, SINGLE.ljust(-(-len(SINGLE) // PAGE) * PAGE, b"\0"))], CODE)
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
