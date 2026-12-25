#!/usr/bin/env python3
"""Is our description of x86-64 right?

Compares what Lean says with the chip of this very computer: it puts one instruction in the memory of another process, sets all of
that process's registers, lets the chip do one step, and looks at everything again. Then it asks LLVM's llvm-mc, which other people
wrote, whether it reads the same bytes as the same instruction. This samples. It proves nothing about the cases it didn't try.

Usage: lake env lean --run scripts/CasesX86.lean | scripts/compare_x86.py      (on Linux, on an Intel or AMD chip)
"""
import collections
import ctypes
import mmap
import os
import random
import signal
import struct
import subprocess
import sys

# The same places as in CasesX86.lean.
CODE = [0x10000, 0xfffff000, 0x700000000000]
DATA = [0x20000, 0xffffb000, 0x710000000000]
PAGE = 4096
# The order in which Linux keeps the registers, and the order in which the chip counts them.
LINUX = ("r15 r14 r13 r12 rbp rbx r11 r10 r9 r8 rax rcx rdx rsi rdi orig_rax pc cs flags rsp ss fs_base gs_base ds es fs gs").split()
CHIP = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
FLAGS = [0, 2, 4, 6, 7, 11]  # carry, parity, half, zero, sign, over
FLAG_BITS = sum(1 << b for b in FLAGS)
DIRECTION = 1 << 10

libc = ctypes.CDLL(None, use_errno=True)
libc.mmap.restype = ctypes.c_void_p
libc.mmap.argtypes = [ctypes.c_void_p, ctypes.c_size_t] + [ctypes.c_int] * 3 + [ctypes.c_long]
libc.ptrace.restype = ctypes.c_long
libc.ptrace.argtypes = [ctypes.c_long, ctypes.c_long, ctypes.c_void_p, ctypes.c_void_p]
TRACE_ME, STEP, GET, SET, GET_REST = 0, 9, 12, 13, 14


def ptrace(what, pid, data=None):
    if libc.ptrace(what, pid, None, data) != 0:
        sys.exit("The other process can't be controlled: " + os.strerror(ctypes.get_errno()))


def other_process():
    pid = os.fork()
    if pid == 0:
        for pages, may in (CODE, mmap.PROT_READ | mmap.PROT_EXEC), (DATA, mmap.PROT_READ | mmap.PROT_WRITE):
            for place in pages:
                # 0x100000: exactly here, and only if nothing is here yet.
                if libc.mmap(place, PAGE, may, mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS | 0x100000, -1, 0) != place:
                    os._exit(1)
        ptrace(TRACE_ME, 0)
        os.kill(os.getpid(), signal.SIGSTOP)
        os._exit(1)
    if not os.WIFSTOPPED(os.waitpid(pid, 0)[1]):
        sys.exit("There's no room for the test pages.")
    with open(f"/proc/{pid}/maps") as f:
        taken = [tuple(int(n, 16) for n in line.split()[0].split("-")) for line in f]
    if any(start <= place + PAGE < end for place in CODE + DATA for start, end in taken):
        sys.exit("There's something right after a test page.")
    return pid


def rest(pid):
    """Everything about floating point, which none of our instructions should change."""
    out = ctypes.create_string_buffer(512)
    ptrace(GET_REST, pid, out)
    return out.raw


cases = []
for line in sys.stdin:
    text, *parts = line.rstrip("\n").split(";")
    cases.append((text, *([int(n) for n in p.split()] for p in parts)))
if len(cases) < 1000:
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


def put(state, core):
    pc, flags, r = core[0], core[1:7], core[7:]
    out = dict(state, pc=pc, **dict(zip(CHIP, r)))
    out["flags"] = state["flags"] & ~FLAG_BITS | sum(f << b for f, b in zip(flags, FLAGS))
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
    now, want = dict(zip(LINUX, regs)), put(state, after)
    for n in LINUX:
        if n != "orig_rax" and now[n] != want[n]:
            sys.exit(f"After '{text}' ({bytes(code).hex(' ')}) from {state}, Lean says {n} = {want[n]:#x}, and the chip {now[n]:#x}.")
    if any(os.pread(box, PAGE, place) != memory[place] for place in DATA) or os.pread(box, PAGE, page) != around:
        sys.exit(f"The chip disagrees about memory after '{text}'.")
    if rest(pid) != rest_before:
        sys.exit(f"'{text}' changed something else.")
    kinds["load" if text.startswith("movzx") else "store" if text.startswith("mov byte") else
          "number" if text.startswith("mov ") and text[-1].isdigit() and "," in text and text.split(", ")[1].isdigit() else text.split()[0]] += 1
os.kill(pid, signal.SIGKILL)
if len(kinds) != 6:
    sys.exit("Not every instruction was tried.")
with open("/proc/cpuinfo") as f:
    chip = next(line.split(":")[1].strip() for line in f if line.startswith("model name"))
print(f"{len(cases)} single instructions ({', '.join(f'{n} {k}' for k, n in kinds.items())}): this chip agrees ({chip}).")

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
