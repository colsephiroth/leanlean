#!/usr/bin/env python3
"""Is our description of x86-64 right?

Compares what Lean says with the chip of this very computer: it puts one instruction in the memory of another process, sets all of that process's registers, lets the chip do one step, and looks at everything again. And it asks
LLVM's llvm-mc, which other people wrote, whether it reads the same bytes as the same instruction.

It also gets some descriptions of single instructions that are wrong on purpose, from WrongX86.lean. The chip has to disagree with every one of them. So if a comparison leaves something out, or if no case
gets there, it stops here.

This samples. It proves nothing about the cases it didn't try. `compare_x86.py` runs the compiled functions.

Usage: lake env lean --run scripts/chips/StepsX86.lean | scripts/chips/steps_x86.py      (on Linux, on an Intel or AMD chip)
"""
import collections
import ctypes
import os
import random
import signal
import subprocess
import sys

from others import same_numbers, write_code
from process_x86 import CHIP, DIRECTION, GET, LINUX, POINTS, READ_RUN, READ_WRITE, SET, SET_REST, SETTING, STEP, libc, other_process, ptrace, rest

# The same places as in StepsX86.lean.
CODE = [0x10000, 0xfffff000, 0x700000000000]
DATA = [0x20000, 0xffffb000, 0x710000000000]
PAGE = 4096
FLAGS = [0, 2, 4, 6, 7, 11]  # carry, parity, half, zero, sign, over
FLAG_BITS = sum(1 << b for b in FLAGS)
OTHER = bytes(255 - b for b in range(256))
RESUME = 1 << 16
SHORT = [r.strip("r") for r in CHIP[:8]] + [r + "d" for r in CHIP[8:]]

cases, planted, ended, seed = [], [], False, None
for line in sys.stdin:
    kind, *parts = line.rstrip("\n").split(";")
    if kind == "step":
        cases.append((parts[0], *([int(n) for n in p.split()] for p in parts[1:])))
    elif kind == "wrong":
        planted.append((parts[0], (parts[1], *([int(n) for n in p.split()] for p in parts[2:]))))
    elif kind == "end":
        ended = True
    elif kind == "seed":
        seed = parts[0]
if not (cases and planted and ended and seed):
    sys.exit("Some of the cases from Lean are missing.")

same_numbers(seed)
pid = other_process([(place, PAGE, READ_RUN) for place in CODE] + [(place, PAGE, READ_WRITE) for place in DATA])
regs = (ctypes.c_ulonglong * len(LINUX))()
ptrace(GET, pid, regs)
base = dict(zip(LINUX, regs), orig_rax=2**64 - 1)
rest_before = rest(pid)
box = os.open(f"/proc/{pid}/mem", os.O_RDWR)
# What Lean has in memory where nobody put anything else. It looks different everywhere.
filled = {place: bytes((a * a // 7 + 3 * a) % 251 for a in range(place, place + PAGE)) for place in DATA}


def put(state, core, now=None):
    """The state with these numbers in it. If Lean says that nobody knows a flag, that's a 2. Then it's whatever it is `now`."""
    pc, flags, r = core[0], core[1:7], core[7:]
    out = dict(state, pc=pc, **dict(zip(CHIP, r)))
    out["flags"] = state["flags"] & ~FLAG_BITS | sum(f << b if f < 2 else now["flags"] & 1 << b for f, b in zip(flags, FLAGS))
    return out


# The registers for numbers with a point, and the chip's setting for them. Lean leaves out what the chip notes about a calculation.
def put_points(core, now=None):
    """All of that, with these numbers in both halves of the registers."""
    out = bytearray(now or rest_before)
    if not now:
        out[SETTING] ^= random.randrange(64)
    for i, (v, upper) in enumerate(zip(core[23:39], core[39:55], strict=True)):
        out[POINTS + 16 * i:POINTS + 16 * i + 16] = (upper << 64 | v).to_bytes(16, "little")
    return bytes(out)


def points_differ(text, want, now):
    """What's wrong with these registers, if anything is. Lean doesn't say what the chip notes about a calculation."""
    want, now = bytearray(want), bytearray(now)
    if text.split()[0] in CALCULATES:
        want[SETTING] = want[SETTING] & ~63 | now[SETTING] & 63
    if want == now:
        return None
    at = next(i for i in range(len(now)) if want[i] != now[i])
    if at < POINTS:
        return "it changes the setting for numbers with a point, or something next to it"
    at = (at - POINTS) // 16
    says, has = (int.from_bytes(b[POINTS + 16 * at:POINTS + 16 * at + 16], "little") for b in (want, now))
    return f"Lean says xmm{at} = {says:#034x}, and the chip {has:#034x}"


CALCULATES = {"addsd", "subsd", "mulsd", "divsd", "sqrtsd", "cmpeqsd", "cmpltsd", "cmplesd", "ucomisd", "cvtsi2sd", "cvttsd2si"}
CARRY, PARITY, HALF, ZERO, SIGN, OVER = range(6)
# The flags that an instruction leaves behind, if it isn't on this list, are either all worked out (`add`, `sub` and `cmp`) or the old ones. For these, Intel's manual says that some of them are undefined.
# Then this chip does something, and another one may do something else. So no chip can tell us, and Lean has to say that nobody knows them, and that of no others.
OPEN = {"and": {HALF}, "or": {HALF}, "xor": {HALF}, "imul": {PARITY, HALF, ZERO, SIGN}, "div": {CARRY, PARITY, HALF, ZERO, SIGN, OVER}}
# What these look at.
LOOKS = {"jne": ZERO, "cmovne": ZERO, "jae": CARRY, "cmovp": PARITY}


def open_flags(text, before):
    """The flags that nobody knows after this instruction."""
    what, last = text.split()[0], text.split()[-1]
    old = {i for i, f in enumerate(before[1:7]) if f == 2}
    if what in ("shl", "shr"):
        n = (before[7 + 1] if last == "cl" else int(last)) % 64
        return old if n == 0 else {HALF} if n == 1 else {HALF, OVER}
    return set() if what in ("add", "sub", "cmp", "ucomisd") else OPEN.get(what, old)


def step(state, code, data):
    """One instruction, with this in memory. Gives back the signal that stopped it, all the registers, and which boxes changed."""
    # Whatever is left of the page gets random bytes, so the chip has to find out by itself where the instruction ends.
    page = state["pc"] // PAGE * PAGE
    around = bytearray(random.randbytes(PAGE))
    around[state["pc"] - page:state["pc"] - page + len(code)] = bytes(code)
    write_code(libc, pid, box, around, page)
    for place in DATA:
        os.pwrite(box, data[place], place)
    regs[:] = [state[n] for n in LINUX]
    ptrace(SET, pid, regs)
    ptrace(STEP, pid)
    status = os.waitpid(pid, 0)[1]
    if not os.WIFSTOPPED(status):
        sys.exit("The other process is gone.")
    ptrace(GET, pid, regs)
    changed = {}
    for place, was in [*data.items(), (page, around)]:
        now = os.pread(box, PAGE, place)
        if now != was:
            changed.update((place + i, b) for i, (a, b) in enumerate(zip(was, now)) if a != b)
    return os.WSTOPSIG(status), dict(zip(LINUX, regs)), changed


def disagrees(case):
    """What's wrong with what Lean says about one instruction, if anything is."""
    text, code, before, wrote, (spot,), there, after, changes, wrote_after = case
    unknown = {i for i, f in enumerate(before[1:7]) if f == 2}
    if any(before[0] <= a < before[0] + len(code) for a in wrote):
        return after and "nobody promises what a core does with bytes that it has just written, and Lean says something"
    if not after and LOOKS.get(text.split()[0]) in unknown:
        return None
    data = dict(filled)
    if there:
        here = spot // PAGE * PAGE
        data[here] = data[here][:spot - here] + bytes(there) + data[here][spot - here + len(there):]
    start = dict(base, flags=base["flags"] | random.choice([0, DIRECTION]))
    # If nobody knows a flag, Lean has to be right with it on and with it off.
    for value in (0, FLAG_BITS) if unknown else (0,):
        state = put(start, before, dict(flags=value))
        points = put_points(before)
        ptrace(SET_REST, pid, points)
        sign, now, changed = step(state, code, data)
        if differ := points_differ(text, put_points(after or before, points), rest(pid)):
            return differ
        if not after:
            # The chip has to refuse it too. It then turns on a flag of its own for debuggers, which no program sees.
            now["flags"] &= ~RESUME
            if sign != signal.SIGFPE or changed or any(now[n] != state[n] for n in LINUX if n != "orig_rax"):
                return "Lean says that it has no meaning, and the chip does it"
            continue
        if sign != signal.SIGTRAP:
            return f"the chip refuses it, with signal {sign}"
        want = put(state, after, now)
        for n in LINUX:
            if n != "orig_rax" and now[n] != want[n]:
                return f"Lean says {n} = {want[n]:#x}, and the chip {now[n]:#x}"
        if changed != dict(zip(changes[::2], changes[1::2])):
            return f"Lean says that memory changes like this: {changes}, and the chip changes {changed}"
    if not after:
        return None
    if (says := {i for i, f in enumerate(after[1:7]) if f == 2}) != (known := open_flags(text, before)):
        return f"these flags are open: {known}, and Lean says {says}"
    # A box counts as written to if the same byte was there before, too. So look once more, with another byte in every box. That's for the instructions that seem to write something, and for some of the others.
    others = step(state, code, {place: was.translate(OTHER) for place, was in data.items()})[2] if changed or wrote_after != wrote or random.random() < 0.1 else {}
    if set(wrote_after) != set(wrote) | set(changed) | set(others):
        return f"Lean says that it has written to {wrote_after} now, and the chip has written to {[*changed, *others]}"
    return None


def kind(text):
    what, last = text.split()[0], text.split()[-1]
    if what in ("mov", "movzx"):
        first = text.split(maxsplit=1)[1].split(", ")[0]
        return ("load" if what == "movzx" and "ptr" in text else "low byte" if what == "movzx" else "store" if first.startswith("byte") else "store eight" if first.startswith("qword") else
                "load eight" if "ptr" in text else "number" if last.isdigit() else "low four bytes" if last.strip("e") in SHORT else "mov")
    if what == "movq":
        return "to xmm" if text.split()[1].startswith("xmm") else "from xmm"
    return "jump to a register" if text.startswith("jmp r") else what + " number" if ", " in text and last.lstrip("-").isdigit() else what


kinds, unclear = collections.Counter(), 0
for case in cases:
    if wrong := disagrees(case):
        sys.exit(f"'{case[0]}' ({bytes(case[1]).hex(' ')}) from {case[2]}: {wrong}.")
    kinds[kind(case[0])] += 1
    unclear += not case[6]
if len(kinds) != 49:
    sys.exit("Not every instruction was tried.")
ptrace(SET_REST, pid, rest_before)
with open("/proc/cpuinfo") as f:
    chip = next(line.split(":")[1].strip() for line in f if line.startswith("model name"))
print(f"{len(cases)} single instructions ({', '.join(f'{n} {k}' for k, n in kinds.items())}): this chip agrees ({chip}). In {unclear} of them, Lean says that it has no meaning.")

# If somebody described the chip like this, would it be noticed?
for what, case in planted:
    if not disagrees(case):
        sys.exit(f"This is wrong on purpose, and nobody notices: {what}. The case is '{case[0]}' from {case[2]}.")
print(f"{len(planted)} descriptions that are wrong on purpose: this chip disagrees with every one of them.")

# A claim about numbers with a point has a condition: the chip has the usual setting for them. With another one, the chip has to do something else. If it didn't, the condition would be for nothing.
usual = rest_before
for what, bits in (("rounds down", 1 << 13), ("rounds up", 1 << 14), ("rounds towards 0", 3 << 13), ("makes very small answers 0", 1 << 15), ("takes very small numbers for 0", 1 << 6)):
    setting = int.from_bytes(usual[SETTING:SETTING + 4], "little")
    rest_before = usual[:SETTING] + (setting | bits).to_bytes(4, "little") + usual[SETTING + 4:]
    if not any(disagrees(case) for case in cases if case[0].split()[0] in CALCULATES):
        sys.exit(f"With a setting that {what}, this chip does the same, so nobody needs the condition about it.")
rest_before = usual
print("5 other settings for numbers with a point: with each of them, this chip does something else.")
os.kill(pid, signal.SIGKILL)

# One line for each instruction. LLVM has to read exactly one instruction from it, and the same one.
given = "\n".join(" ".join(f"{b:#04x}" for b in c[1]) for c in cases)
listing = subprocess.run(["llvm-mc", "-triple=x86_64", "-disassemble", "-output-asm-variant=1"], capture_output=True, text=True, input=given)
theirs = [" ".join(t.split()) for t in listing.stdout.splitlines() if t.strip() and t.strip() != ".text"]
if listing.returncode != 0 or len(theirs) != len(cases):
    sys.exit(f"LLVM found {len(theirs)} instructions in {len(cases)}.\n{listing.stderr[:300]}")
for (text, code, *_), t in zip(cases, theirs):
    if t != text:
        sys.exit(f"We read {bytes(code).hex(' ')} as '{text}', and LLVM as '{t}'.")
print(f"{len({tuple(c[1]) for c in cases})} different instructions: LLVM reads all of them the same way.")
