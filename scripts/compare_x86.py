#!/usr/bin/env python3
"""Is our description of x86-64 right?

Compares what Lean says with the chip of this very computer: it puts one instruction in the memory of another process, sets all of
that process's registers, lets the chip do one step, and looks at everything again. Then it does the same with each compiled function, from the
call to the return. And it asks LLVM's llvm-mc, which other people wrote, whether it reads the same bytes as the same instruction. This samples. It
proves nothing about the cases it didn't try.

Usage: lake env lean --run scripts/CasesX86.lean | scripts/compare_x86.py      (on Linux, on an Intel or AMD chip)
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

from functions import (BLOCKS, SIZE, TOWER, TOWER_SIZE, WHOLE, WHOLE_SIZE, check, check_algebra, check_fresh, check_handed, check_heap, check_kept, check_making, check_refs, check_rows, check_values,
                       read_made)

# The same places as in CasesX86.lean.
CODE = [0x10000, 0xfffff000, 0x700000000000]
DATA = [0x20000, 0xffffb000, 0x710000000000]
PAGE = 4096
# For whole functions: some pages of code, blocks of up to three pages, and a stack.
FUNCTION, FUNCTION_SIZE, STACK = 0x40000, 32 * PAGE, 0x730000000000
# The order in which Linux keeps the registers, and the order in which the chip counts them.
LINUX = ("r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig_rax pc cs flags rsp ss fs_base gs_base ds es fs gs").split()
CHIP = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
FLAGS = [0, 2, 4, 6, 7, 11]  # carry, parity, half, zero, sign, over
FLAG_BITS = sum(1 << b for b in FLAGS)
DIRECTION = 1 << 10
SHORT = [r.strip("r") for r in CHIP[:8]] + [r + "d" for r in CHIP[8:]]

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t] + [ctypes.c_int] * 3 + [ctypes.c_long]
libc.ptrace.restype = ctypes.c_long
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
TRACE_ME, GO, STEP, GET, SET, GET_REST = 0, 7, 9, 12, 13, 14


def ptrace(what, pid, data=None):
    if libc.ptrace(what, pid, None, data) != 0:
        sys.exit("The other process can't be controlled: " + os.strerror(ctypes.get_errno()))


def other_process():
    pid = os.fork()
    if pid == 0:
        read, write, run = mmap.PROT_READ, mmap.PROT_WRITE, mmap.PROT_EXEC
        for pages, size, may in ((CODE, PAGE, read | run), ([FUNCTION], FUNCTION_SIZE, read | run), (DATA + [STACK], PAGE, read | write), ([BLOCKS], SIZE, read | write), ([WHOLE], WHOLE_SIZE, read | write), ([TOWER], TOWER_SIZE, read | write)):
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
    if any(start <= after < end for after in [p + PAGE for p in CODE + DATA + [STACK]] + [BLOCKS + SIZE, WHOLE + WHOLE_SIZE, TOWER + TOWER_SIZE] for start, end in taken):
        sys.exit("There's something right after a test page.")
    return pid


def rest(pid):
    """Everything about floating point, which none of our instructions should change."""
    out = ctypes.create_string_buffer(512)
    ptrace(GET_REST, pid, out)
    return out.raw


cases, codes, heap_codes, value_codes, row_codes, make_codes, ref_codes, hand_codes, new_codes, algebra, formulas, kept_codes, kept = [], {}, {}, {}, {}, {}, {}, {}, {}, {}, [], {}, []
for line in sys.stdin:
    kind, *parts = line.rstrip("\n").split(";")
    if kind == "step":
        cases.append((parts[0], *([int(n) for n in p.split()] for p in parts[1:])))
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
if len(cases) < 1000 or not codes:
    sys.exit("The cases from Lean are missing.")

random.seed(1)
pid = other_process()
regs = (ctypes.c_ulonglong * len(LINUX))()
ptrace(GET, pid, regs)
base = dict(zip(LINUX, regs), orig_rax=2**64 - 1)
rest_before = rest(pid)
memory = {place: bytearray(random.randbytes(PAGE)) for place in DATA}
box = os.open(f"/proc/{pid}/mem", os.O_RDWR)
for place in DATA:
    os.pwrite(box, memory[place], place)


def put(state, core, now=None):
    """The state with these numbers in it. If Lean says that nobody knows a flag, that's a 2. Then it's whatever it is `now`."""
    pc, flags, r = core[0], core[1:7], core[7:]
    out = dict(state, pc=pc, **dict(zip(CHIP, r)))
    out["flags"] = state["flags"] & ~FLAG_BITS | sum(f << b if f < 2 else now["flags"] & 1 << b for f, b in zip(flags, FLAGS))
    return out


kinds = collections.Counter()
for text, code, before, after, (spot,), there, then in cases:
    page = before[0] // PAGE * PAGE
    # Whatever is left of the page gets random bytes, so the chip has to find out by itself where the instruction ends.
    around = bytearray(random.randbytes(PAGE))
    around[before[0] - page:before[0] - page + len(code)] = bytes(code)
    os.pwrite(box, around, page)
    if there:
        here = spot // PAGE * PAGE
        memory[here][spot - here:spot - here + len(there)] = bytes(there)
        os.pwrite(box, bytes(there), spot)
        memory[here][spot - here:spot - here + len(then)] = bytes(then)
    state = put(dict(base, flags=base["flags"] | random.choice([0, DIRECTION])), before)
    regs[:] = [state[n] for n in LINUX]
    ptrace(SET, pid, regs)
    ptrace(STEP, pid)
    status = os.waitpid(pid, 0)[1]
    if not os.WIFSTOPPED(status) or os.WSTOPSIG(status) != signal.SIGTRAP:
        sys.exit(f"The chip couldn't do '{text}' ({bytes(code).hex(' ')}).")
    ptrace(GET, pid, regs)
    now = dict(zip(LINUX, regs))
    want = put(state, after, now)
    for n in LINUX:
        if n != "orig_rax" and now[n] != want[n]:
            sys.exit(f"After '{text}' ({bytes(code).hex(' ')}) from {state}, Lean says {n} = {want[n]:#x}, and the chip {now[n]:#x}.")
    if any(os.pread(box, PAGE, place) != memory[place] for place in DATA) or os.pread(box, PAGE, page) != around:
        sys.exit(f"The chip disagrees about memory after '{text}'.")
    if rest(pid) != rest_before:
        sys.exit(f"'{text}' changed something else.")
    kinds["load" if text.startswith("movzx") and "ptr" in text else "low byte" if text.startswith("movzx") else "store" if text.startswith("mov byte") else "store eight" if text.startswith("mov qword") else
          "load eight" if "qword ptr" in text else
          "number" if text.startswith("mov ") and text.split(", ")[1].isdigit() else "low four bytes" if text.startswith("mov ") and text.split(", ")[1].strip("e") in SHORT else
          text.split()[0] + " number" if text.split(", ")[-1].lstrip("-").isdigit() else
          "jump to a register" if text.startswith("jmp r") else text.split()[0]] += 1
if len(kinds) != 35:
    sys.exit("Not every instruction was tried.")
with open("/proc/cpuinfo") as f:
    chip = next(line.split(":")[1].strip() for line in f if line.startswith("model name"))
print(f"{len(cases)} single instructions ({', '.join(f'{n} {k}' for k, n in kinds.items())}): this chip agrees ({chip}).")



# Whole functions, at full speed. The place to go back to has an instruction that stops the process.
PASSED = "rdi rsi rdx rcx r8 r9".split()
THEIRS = "rbx rbp r12 r13 r14 r15".split()
BACK = FUNCTION + FUNCTION_SIZE - 1
memory = {BLOCKS: bytearray(random.randbytes(SIZE)), STACK: bytearray(random.randbytes(PAGE))}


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


def call(name, stack, code, *args, at_=STACK, size=PAGE):
    """Call the code the way any program on Linux does. It has to leave alone what isn't its own. The registers without an argument have anything in them."""
    if len(code) >= FUNCTION_SIZE:
        sys.exit(f"{name} is longer than this script expects.")
    os.pwrite(box, code.ljust(FUNCTION_SIZE - 1, b"\xcc") + b"\xcc", FUNCTION)
    # Below the stack page there's nothing. Often there's just as much room as the function says it needs, and not a byte more. A function starts with the
    # stack pointer at 8 more than a multiple of 16.
    if stack + 16 > size:
        sys.exit(f"{name} needs {stack} bytes of stack, and this script can't give it that.")
    lowest = (at_ + stack + 7) // 16 * 16 + 8
    sp = random.choice([lowest, lowest + 16 * random.randrange((at_ + size - lowest) // 16)])
    memory[at_][sp - at_:sp - at_ + 8] = BACK.to_bytes(8, "little")
    for place, data in memory.items():
        os.pwrite(box, data, place)
    before = dict({**base, **{r: random.getrandbits(64) for r in CHIP}, **dict(zip(PASSED, args))}, rsp=sp, pc=FUNCTION)
    after = go(name, before)
    if after["pc"] != BACK + 1 or after["rsp"] != sp + 8 or any(after[r] != before[r] for r in THEIRS):
        sys.exit(f"{name} didn't come back the way it should.")
    if after["flags"] & DIRECTION != before["flags"] & DIRECTION or rest(pid) != rest_before:
        sys.exit(f"{name} changed something else.")
    # What it left on its own part of the stack is anybody's guess. The rest is checked later.
    memory[at_][sp - stack - at_:sp - at_] = os.pread(box, stack, sp - stack)
    return after["rax"], after["rdx"]


def beside(name, code, others):
    """The same code with some other functions behind it, in any order and with some bytes in between, and where each of them starts."""
    places = {}
    for n, c in random.sample(list(others.items()), len(others)):
        code += b"\xcc" * random.randrange(20)
        places[n] = FUNCTION + len(code)
        code += c
    if len(code) >= FUNCTION_SIZE:
        sys.exit(f"There's no room for {name} and the functions that it gets.")
    return code, places


def before_new(name, code, block, calling):
    """The code of a function with the new functions' code behind it, the same with `calling` in its place, and where all of it ends."""
    between = b"\xcc" * random.randrange(20)
    n = len(code) + len(between)
    if n + len(block) >= FUNCTION_SIZE:
        sys.exit(f"There's no room for {name} and the functions that it makes.")
    return code + between + block, calling.ljust(n, b"\xcc") + block, FUNCTION + n + len(block)


def same_memory(name):
    if any(os.pread(box, len(data), place) != data for place, data in memory.items()):
        sys.exit(f"{name} left something in memory that shouldn't be there.")


check(codes, {"addEight", "byteAt", "minusEach", "callsWithEight"}, call, memory[BLOCKS], same_memory, "on this chip")
check_heap(heap_codes, call, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_values(value_codes, call, memory[BLOCKS], same_memory, "on this chip")
check_rows(row_codes, call, memory[BLOCKS], same_memory, "on this chip")
check_making({"Making." + n: c for n, c in make_codes.items()}, call, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_refs(ref_codes, call, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_handed(hand_codes, call, beside, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")
check_fresh(new_codes, call, before_new, memory[BLOCKS], lambda: os.pread(box, SIZE, BLOCKS), same_memory, "on this chip")

memory = {WHOLE: bytearray(random.randbytes(WHOLE_SIZE)), TOWER: bytearray(random.randbytes(TOWER_SIZE))}
for name, (stack, code) in algebra.items():
    check_algebra(name, stack, code, formulas, functools.partial(call, at_=TOWER, size=TOWER_SIZE), memory[WHOLE], lambda: os.pread(box, WHOLE_SIZE, WHOLE), same_memory, "on this chip")
check_kept(kept_codes, kept, functools.partial(call, at_=TOWER, size=TOWER_SIZE), memory[WHOLE], lambda: os.pread(box, WHOLE_SIZE, WHOLE), same_memory, "on this chip")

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
