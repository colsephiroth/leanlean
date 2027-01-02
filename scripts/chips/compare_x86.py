#!/usr/bin/env python3
"""Is our description of x86-64 right?

Compares what Lean says with the chip of this very computer: it puts one instruction in the memory of another process, sets all of
that process's registers, lets the chip do one step, and looks at everything again. Then it does the same with each compiled function, from the
call to the return. And it asks LLVM's llvm-mc, which other people wrote, whether it reads the same bytes as the same instruction.

It also gets some descriptions of single instructions that are wrong on purpose, from WrongX86.lean. The chip has to disagree with every one of them. So if a comparison leaves something out, or if no case
gets there, it stops here.

This samples. It proves nothing about the cases it didn't try.

Usage: lake env lean --run scripts/chips/CasesX86.lean | scripts/chips/compare_x86.py      (on Linux, on an Intel or AMD chip)
"""
import collections
import ctypes
import functools
import json
import mmap
import os
import random
import signal
import struct
import subprocess
import sys

from functions import (BLOCKS, C_ON_POINTS, KINDS, ONLY_ARM, SIZE, TOWER, TOWER_SIZE, WHOLE, WHOLE_SIZE, check, check_acting, check_algebra, check_defaults, check_fresh, check_handed, check_heap, check_inside, check_kept, check_making, check_refs, check_rows, check_tall, check_values,
                       read_function, read_made)
from others import same_numbers, write_code

# The same places as in CasesX86.lean.
CODE = [0x10000, 0xfffff000, 0x700000000000]
DATA = [0x20000, 0xffffb000, 0x710000000000]
PAGE = 4096
# For whole functions: some pages of code, blocks of up to three pages, and a stack.
FUNCTION, FUNCTION_SIZE, STACK, STACK_SIZE = 0x40000, 32 * PAGE, 0x730000000000, 3 * PAGE
# The order in which Linux keeps the registers, and the order in which the chip counts them.
LINUX = ("r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig_rax pc cs flags rsp ss fs_base gs_base ds es fs gs").split()
CHIP = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
FLAGS = [0, 2, 4, 6, 7, 11]  # carry, parity, half, zero, sign, over
FLAG_BITS = sum(1 << b for b in FLAGS)
OTHER = bytes(255 - b for b in range(256))
DIRECTION, RESUME = 1 << 10, 1 << 16
SHORT = [r.strip("r") for r in CHIP[:8]] + [r + "d" for r in CHIP[8:]]

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t] + [ctypes.c_int] * 3 + [ctypes.c_long]
libc.ptrace.restype = ctypes.c_long
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
TRACE_ME, GO, STEP, GET, SET, GET_REST, SET_REST = 0, 7, 9, 12, 13, 14, 15


def ptrace(what, pid, data=None):
    if libc.ptrace(what, pid, None, data) != 0:
        sys.exit("The other process can't be controlled: " + os.strerror(ctypes.get_errno()))


def other_process():
    pid = os.fork()
    if pid == 0:
        read, write, run = mmap.PROT_READ, mmap.PROT_WRITE, mmap.PROT_EXEC
        for pages, size, may in ((CODE, PAGE, read | run), ([FUNCTION], FUNCTION_SIZE, read | run), (DATA, PAGE, read | write), ([STACK], STACK_SIZE, read | write), ([BLOCKS], SIZE, read | write), ([WHOLE], WHOLE_SIZE, read | write), ([TOWER], TOWER_SIZE, read | write)):
            for place in pages:
                # 0x100000: exactly here, and only if nothing is here yet.
                if libc.mmap(place, size, may, mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS | 0x100000, -1, 0) != place:
                    os._exit(1)
        ptrace(TRACE_ME, 0)
        os.kill(os.getpid(), signal.SIGSTOP)
        os._exit(1)
    if not os.WIFSTOPPED(os.waitpid(pid, 0)[1]):
        sys.exit("There's no room for the test pages.")
    with open(f"/proc/{pid}/maps") as f:
        taken = [tuple(int(n, 16) for n in line.split()[0].split("-")) for line in f]
    if any(start <= after < end for after in [p + PAGE for p in CODE + DATA] + [STACK + STACK_SIZE, BLOCKS + SIZE, WHOLE + WHOLE_SIZE, TOWER + TOWER_SIZE] for start, end in taken):
        sys.exit("There's something right after a test page.")
    return pid


def rest(pid):
    """Everything about numbers with a point. Only the instructions for those should change any of it, and nothing should change the chip's setting for them."""
    out = ctypes.create_string_buffer(512)
    ptrace(GET_REST, pid, out)
    return out.raw


cases, planted, ended, found, formulas, lean, tries, inside = [], [], False, {k: {} for k in KINDS}, [], [], [], []
seed = None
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
if not (cases and planted and found["code"] and ended and seed):
    sys.exit("Some of the cases from Lean are missing.")

same_numbers(seed)
pid = other_process()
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


# Where the setting for numbers with a point is in there. The chip notes in its lowest six bits what happened in a calculation, and Lean leaves those out. And where the registers are: 16 bytes for each.
SETTING, POINTS = 24, 160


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
ptrace(SET_REST, pid, rest_before)
print("5 other settings for numbers with a point: with each of them, this chip does something else.")


# Whole functions, at full speed. The place to go back to has an instruction that stops the process.
PASSED = "rdi rsi rdx rcx r8 r9".split()
THEIRS = "rbx rbp r12 r13 r14 r15".split()
BACK = FUNCTION + FUNCTION_SIZE - 1
memory = {BLOCKS: bytearray(random.randbytes(SIZE)), STACK: bytearray(random.randbytes(STACK_SIZE))}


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


check(found["code"], ONLY_ARM, call, memory[BLOCKS], same_memory, "on this chip")
check_heap(found["heap"], ONLY_ARM, call, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_values(found["value"], ONLY_ARM, call, memory[BLOCKS], same_memory, "on this chip")
check_defaults(lean)
check_rows(found["row"], ONLY_ARM, call, memory[BLOCKS], same_memory, "on this chip")
check_making(found["make"], ONLY_ARM, call, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_inside(inside)
check_refs(found["refs"], ONLY_ARM, call, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_handed(found["hand"], ONLY_ARM, call, beside, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_acting(found["act"], ONLY_ARM, call, beside, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_fresh(found["new"], found["hand"], ONLY_ARM, call, before_new, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")

memory = {WHOLE: bytearray(random.randbytes(WHOLE_SIZE)), TOWER: bytearray(random.randbytes(TOWER_SIZE))}
check_algebra(found["algebra"], formulas, functools.partial(call, at_=TOWER, size=TOWER_SIZE), memory[WHOLE], lambda: os.pread(box, WHOLE_SIZE, WHOLE), same_memory, "on this chip")
check_kept(found["kept"], tries, functools.partial(call, at_=TOWER, size=TOWER_SIZE), memory[WHOLE], lambda: os.pread(box, WHOLE_SIZE, WHOLE), same_memory, "on this chip")
check_tall(found["code"], functools.partial(call, at_=TOWER, size=TOWER_SIZE), same_memory, "on this chip")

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
