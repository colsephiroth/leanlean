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
import math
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
# For whole functions: a page of code, blocks of up to three pages, and a stack.
FUNCTION, BLOCKS, STACK = 0x40000, 0x720000000000, 0x730000000000
SIZE = 3 * PAGE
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
TRACE_ME, GO, STEP, GET, SET, GET_REST = 0, 7, 9, 12, 13, 14


def ptrace(what, pid, data=None):
    if libc.ptrace(what, pid, None, data) != 0:
        sys.exit("The other process can't be controlled: " + os.strerror(ctypes.get_errno()))


def other_process():
    pid = os.fork()
    if pid == 0:
        read, write, run = mmap.PROT_READ, mmap.PROT_WRITE, mmap.PROT_EXEC
        for pages, size, may in ((CODE + [FUNCTION], PAGE, read | run), (DATA + [STACK], PAGE, read | write), ([BLOCKS], SIZE, read | write)):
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
    if any(start <= after < end for after in [p + PAGE for p in CODE + DATA + [STACK]] + [BLOCKS + SIZE] for start, end in taken):
        sys.exit("There's something right after a test page.")
    return pid


def rest(pid):
    """Everything about floating point, which none of our instructions should change."""
    out = ctypes.create_string_buffer(512)
    ptrace(GET_REST, pid, out)
    return out.raw


cases, codes, heap_codes = [], {}, {}
for line in sys.stdin:
    kind, *parts = line.rstrip("\n").split(";")
    if kind == "step":
        cases.append((parts[0], *([int(n) for n in p.split()] for p in parts[1:])))
    elif kind in ("code", "heap"):
        (codes if kind == "code" else heap_codes)[parts[0]] = [int(n) for n in parts[1].split()], bytes(int(n) for n in parts[2].split())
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
    kinds["load" if text.startswith("movzx") and "ptr" in text else "low byte" if text.startswith("movzx") else "store" if text.startswith("mov byte") else "store eight" if text.startswith("mov qword") else
          "load eight" if "qword ptr" in text else
          "number" if text.startswith("mov ") and text[-1].isdigit() and "," in text and text.split(", ")[1].isdigit() else text.split()[0]] += 1
if len(kinds) != 17:
    sys.exit("Not every instruction was tried.")
with open("/proc/cpuinfo") as f:
    chip = next(line.split(":")[1].strip() for line in f if line.startswith("model name"))
print(f"{len(cases)} single instructions ({', '.join(f'{n} {k}' for k, n in kinds.items())}): this chip agrees ({chip}).")



# Whole functions, at full speed. The place to go back to has an instruction that stops the process.
PASSED = "rdi rsi rdx rcx r8 r9".split()
THEIRS = "rbx rbp r12 r13 r14 r15".split()
BACK = FUNCTION + PAGE - 1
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


def call(name, stack, code, *args):
    """Call the code the way any program on Linux does. It has to leave alone what isn't its own. The registers without an argument have anything in them."""
    os.pwrite(box, code.ljust(PAGE - 1, b"\xcc") + b"\xcc", FUNCTION)
    # Below the stack page there's nothing. Often there's just as much room as the function says it needs, and not a byte more. A function starts with the
    # stack pointer at 8 more than a multiple of 16.
    lowest = (STACK + stack + 7) // 16 * 16 + 8
    sp = random.choice([lowest, lowest + 16 * random.randrange((STACK + PAGE - lowest) // 16)])
    memory[STACK][sp - STACK:sp - STACK + 8] = BACK.to_bytes(8, "little")
    for place, data in memory.items():
        os.pwrite(box, data, place)
    before = dict({**base, **{r: random.getrandbits(64) for r in CHIP}, **dict(zip(PASSED, args))}, rsp=sp, pc=FUNCTION)
    after = go(name, before)
    if after["pc"] != BACK + 1 or after["rsp"] != sp + 8 or any(after[r] != before[r] for r in THEIRS):
        sys.exit(f"{name} didn't come back the way it should.")
    if after["flags"] & DIRECTION != before["flags"] & DIRECTION or rest(pid) != rest_before:
        sys.exit(f"{name} changed something else.")
    # What it left on its own part of the stack is anybody's guess. The rest is checked later.
    memory[STACK][sp - stack - STACK:sp - STACK] = os.pread(box, stack, sp - stack)
    return after["rax"], after["rdx"]


def same_memory(name):
    if any(os.pread(box, len(data), place) != data for place, data in memory.items()):
        sys.exit(f"{name} left something in memory that shouldn't be there.")


def anything():
    return random.choice([0, 1, 2**63 - 1, 2**63, 2**64 - 1, random.randrange(12), random.getrandbits(64), random.getrandbits(64)])


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def first_few(n, x):
    out = 0
    for i in range(min(n, 7)):
        out += x
        if i != 3:
            x += 1
    return out


A, SMALL = anything, lambda: random.randrange(100)
# What each function gets, and what the answer is.
ON_NUMBERS = {
    "double": ([A], lambda x: 2 * x), "quadruple": ([A], lambda x: 4 * x), "plusTen": ([A], lambda x: x + 10), "plusMany": ([A], lambda x: x + 2**32 - 1),
    "tripled": ([A], lambda x: 3 * x), "nineTimes": ([A], lambda x: 9 * x), "thirteenTimes": ([A], lambda x: 13 * x),
    "eightyOneTimes": ([A], lambda x: 81 * x), "polynomial": ([A], lambda x: x * x + 5 * x + 1),
    "polynomialTwice": ([A], lambda x: (x * x + 5 * x + 1)**2 + 5 * (x * x + 5 * x + 1) + 1), "square": ([A], lambda x: x * x),
    "addThree": ([A] * 3, lambda x, y, z: x + y + z), "sixNumbers": ([A] * 6, lambda a, b, c, d, e, f: a - b + c - d + e - f),
    "turnsThemAround": ([A] * 6, lambda a, b, c, d, e, f: f - e + d - c + b), "larger": ([A] * 2, max), "inOrder": ([A] * 2, lambda x, y: (min(x, y), max(x, y))),
    "describe": ([A], lambda x: 10 if x == 0 else 20 if x == 1 else x - 1), "isLetter": ([lambda: random.randrange(256)], lambda c: chr(c).isascii() and chr(c).isalpha()),
    "gcd": ([lambda: random.randrange(5000)] * 2, math.gcd), "countDown": ([lambda: random.randrange(5000), A], lambda x, steps: x + steps),
    "product": ([A] * 2, lambda x, y: x * y), "factorial": ([SMALL], math.factorial), "sumTo": ([SMALL], lambda n: n * (n + 1) // 2), "fib": ([lambda: random.randrange(18)], fib),
    "sumBoth": ([SMALL] * 2, lambda m, n: max(m, n) * (max(m, n) + 1) // 2), "firstFew": ([A, A], first_few)}
# How much of the stack, if the claim has the argument in it.
DEPENDS = {"sumTo": lambda n: n, "fib": lambda n: n, "factorial": lambda n: n, "sumBoth": lambda m, n: 100 * m + n}


def nothing(b):
    return ()


def a_byte(b):
    return random.randrange(256),


# For each function that changes a block: how long the block has to be, what else it gets, and what the bytes are afterwards.
CHANGES = {
    "good": (1, nothing, lambda b: {0: 7}), "four": (5001, nothing, lambda b: {0: 7, 1: 8, 4095: 9, 5000: 10}), "same": (0, nothing, lambda b: {}),
    "lendsThenWrites": (3, nothing, lambda b: {0: b[0] + b[2]}), "swapTwo": (2, nothing, lambda b: {0: b[1], 1: b[0]}),
    "countUp": (1, nothing, lambda b: {0: b[0] + 1}), "lendsInBetween": (2, nothing, lambda b: {0: 7, 1: b[0] + 7}), "stamp": (1, nothing, lambda b: {0: sum(b)}),
    "maybe": (1, nothing, lambda b: {} if len(b) == 3 else {0: 7}),
    "chooseThenWrite": (2, lambda b: (random.randrange(20),), lambda b, x: {**({0: 1} if x == 3 else {}), 1: 1 if x < 10 else 2}),
    "fill": (0, lambda b: (random.randrange(len(b) + 2), *a_byte(b)), lambda b, i, v: {k: v for k in range(i, len(b))}),
    "fillFor": (0, a_byte, lambda b, v: {k: v for k in range(len(b))})}
# The same for the ones that only look.
LOOKS = {"first": (1, nothing, lambda b: b[0]), "sumOfThree": (3, nothing, lambda b: b[0] + b[1] + b[2]), "lengthOf": (0, nothing, len),
         "lendsItOn": (2, nothing, lambda b: b[0] + 3 * b[1]), "checksum": (0, nothing, lambda b: sum(b) % 256), "checksumToo": (0, nothing, lambda b: sum(b) % 256),
         "byteOr": (0, lambda b: (random.choice([0, len(b) - 1, len(b), anything()]) % 2**64, *a_byte(b)), lambda b, i, other: b[i] if i < len(b) else other),
         "total": (0, lambda b: (anything(), random.randrange(len(b) + 2)), lambda b, start, i: start + sum(b[i:])),
         "totalFor": (0, nothing, sum), "countFirst": (1, nothing, lambda b: b.count(b[0]))}
ON_A_BYTE = {"raise", "isRaised"}
ON_TWO_BLOCKS = {"copyByte", "equal", "dots", "dotted"}
if set(codes) != set(ON_NUMBERS) | set(CHANGES) | set(LOOKS) | ON_A_BYTE | ON_TWO_BLOCKS:
    sys.exit("The compiled functions aren't the ones that this script knows.")


def number(answer, want):
    """Only one register counts, unless the answer is two numbers."""
    return answer == want if isinstance(want, tuple) else answer[0] == want % 2**64


for name, (stacks, code) in codes.items():
    for _ in range(300):
        stack, changed = stacks[0], {}
        if name in ON_NUMBERS:
            gets, what = ON_NUMBERS[name]
            args = [g() for g in gets]
            if name in DEPENDS:
                stack = stacks[DEPENDS[name](*args)]
            right = number(call(name, stack, code, *args), what(*args))
        elif name in ON_TWO_BLOCKS:
            # Two blocks, one after the other, often with nothing in between.
            size = random.randint(1, SIZE // 2)
            other = random.choice([size, random.randint(1, SIZE // 2)])
            place, place2 = random.choice([SIZE // 2 - size, 0]), random.choice([SIZE // 2, SIZE - other])
            if name == "equal":
                if size == other and random.random() < 0.7:
                    memory[BLOCKS][place2:place2 + other] = memory[BLOCKS][place:place + size]
                    if random.random() < 0.5:
                        memory[BLOCKS][place2 + random.randrange(other)] ^= 1
                same = memory[BLOCKS][place:place + size] == memory[BLOCKS][place2:place2 + other]
                right = number(call(name, stack, code, size, BLOCKS + place, other, BLOCKS + place2), same)
            elif name != "copyByte":
                n = [random.randint(0, min(size, other))] if name == "dots" else []
                both = zip(memory[BLOCKS][place:place + (n or [size])[0]], memory[BLOCKS][place2:place2 + (n or [other])[0]])
                right = number(call(name, stack, code, size, BLOCKS + place, other, BLOCKS + place2, *n), sum(x * y for x, y in both))
            else:
                i, j = random.choice([0, size - 1]), random.choice([0, other - 1])
                right = call(name, stack, code, size, BLOCKS + place, other, BLOCKS + place2, i, j) == (other, BLOCKS + place2)
                changed = {place2 + j: memory[BLOCKS][place + i]}
        else:
            # Blocks of any size at any place, often right up against the end of memory.
            least, more, what = (1, nothing, None) if name in ON_A_BYTE else CHANGES.get(name) or LOOKS[name]
            size = random.choice([least, random.randint(least, SIZE)])
            place = random.choice([0, SIZE - size, random.randint(0, SIZE - size)])
            block, address = bytes(memory[BLOCKS][place:place + size]), BLOCKS + place
            args = more(block)
            if name in ON_A_BYTE:
                right = number(call(name, stack, code, address), block[0] if name == "isRaised" else address)
                changed = {place: 1} if name == "raise" else {}
            elif name in LOOKS:
                right = number(call(name, stack, code, size, address, *args), what(block, *args))
            else:
                right = call(name, stack, code, size, address, *args) == (size, address)
                changed = {place + i: v % 256 for i, v in what(block, *args).items()}
        for i, v in changed.items():
            memory[BLOCKS][i] = v
        if not right:
            sys.exit(f"{name} gave a wrong answer.")
        same_memory(name)
print(f"{len(codes)} compiled functions ({', '.join(f'{n} {len(c)}' for n, (_, c) in codes.items())} bytes): right 300 times each on this chip.")


# The heap, and functions that ask it for memory. The heap gets a row of boxes in BLOCKS, often a small one, so memory really runs out. Everything around it is somebody else's.
# This is the plain version of what `Heap.lean` says, written once more by hand: a list of free rows in order.
class Heap:
    def __init__(self, start, size):
        self.head, self.free = start, [(start + 8, size - 8)]

    def new(self, n):
        n = max(n, 16)
        for i, (at_, size) in enumerate(self.free):
            if size == n or size >= n + 16:
                self.free[i:i + 1] = [(at_, size - n)] if size != n else []
                return n, at_ + size - n
        return 0, 0

    def back(self, n, at_):
        rows = []
        for a, s in sorted(self.free + [(at_, n)]):
            if rows and sum(rows[-1]) == a:
                rows[-1] = rows[-1][0], rows[-1][1] + s
            else:
                rows.append((a, s))
        self.free = rows


def notes(name, head, first, last):
    """What the notes in memory say is free."""
    data = memory[BLOCKS]
    word = lambda a: int.from_bytes(data[a - BLOCKS:a - BLOCKS + 8], "little")
    rows, at_ = [], word(head)
    while at_ != 0:
        if not first <= at_ <= last - 16 or len(rows) > SIZE // 16:
            sys.exit(f"After {name}, the notes in the heap make no sense.")
        rows.append((at_, word(at_ + 8)))
        at_ = word(at_)
    return rows


ran_out, asked = 0, collections.Counter()
for _ in range(150):
    size = random.choice([24, 40, 64, 100, random.randint(24, 400), random.randint(24, SIZE), SIZE])
    first = BLOCKS + random.choice([0, SIZE - size, random.randint(0, SIZE - size)])
    # Blocks that somebody has: where, and what's in them. Right in the heap, or anywhere outside.
    blocks, model = {}, None

    def run(name, *args, stack=0):
        """Call it, and then look at everything: only the heap's free rows may have changed, and the blocks that this function got to keep."""
        stacks, code = heap_codes[name]
        before = bytes(memory[BLOCKS])
        answer = call(name, stacks[stack], code, *args)
        memory[BLOCKS][:] = os.pread(box, SIZE, BLOCKS)
        same_memory(name)
        outside = lambda d: d[:first - BLOCKS] + d[first - BLOCKS + size:]
        if outside(before) != outside(bytes(memory[BLOCKS])):
            sys.exit(f"{name} changed something outside of the heap.")
        for (n, a), data in blocks.items():
            if memory[BLOCKS][a - BLOCKS:a - BLOCKS + n] != data:
                sys.exit(f"{name} changed a block that isn't its own.")
        if notes(name, model.head, first, first + size) != model.free:
            sys.exit(f"After {name}, the heap has {notes(name, model.head, first, first + size)}, and it should have {model.free}.")
        asked[name] += 1
        return answer

    def keep(name, answer, want, data):
        global ran_out
        if answer != want:
            sys.exit(f"{name} answered {answer}, and it should have been {want}.")
        if want == (0, 0):
            ran_out += 1
        elif bytes(memory[BLOCKS][want[1] - BLOCKS:sum(want) - BLOCKS]) != bytes(data):
            sys.exit(f"{name} gave back the wrong bytes.")
        else:
            blocks[want] = bytes(data)

    def got(name, answer, want):
        global ran_out
        if answer != want:
            sys.exit(f"{name} answered {answer}, and it should have been {want}.")
        ran_out += want == (0, 0)

    model = Heap(first, size)
    if run("make", size, first)[0] != first:
        sys.exit("make put the heap somewhere else.")
    H = model.head
    for _ in range(60):
        n = random.choice([0, 1, 15, 16, 17, 32, random.randrange(size), random.randrange(100), size, 2**63, 2**64 - 1])
        zeros = bytes(max(n, 16)) if n < 2**20 else b""
        mine = random.choice(list(blocks)) if blocks else None
        what = random.choice(["new", "new", "new", "twoBlocks", "orSmaller", "many", "deep", "atMost", "isThereRoom", "justSayNo"] +
                             ["back", "back", "copy", "twoCopies", "grow", "replace", "sizeOnly", "readThenFree"] * (mine is not None))
        if what == "new":
            want = model.new(n)
            keep(what, run(what, H, n), want, zeros)
        elif what == "atMost":
            limit = random.choice([n, 0, 50, size])
            want = model.new(n) if n <= limit else (0, 0)
            keep(what, run(what, n, limit, H), want, zeros)
        elif what == "twoBlocks":
            q, one = random.randrange(2), model.new(n)
            two = model.new(n) if one != (0, 0) else (0, 0)
            if two == (0, 0) and one != (0, 0):
                model.back(*one)
            want = (0, 0) if two == (0, 0) else one if q else two
            if two != (0, 0):
                model.back(*(two if q else one))
            keep(what, run(what, n, q, H), want, bytes([1 if q else 2]) + zeros[1:])
        elif what == "orSmaller":
            want = model.new(n)
            if want == (0, 0):
                want, zeros = model.new(16), bytes(16)
            keep(what, run(what, n, H), want, zeros)
        elif what == "many":
            times, works = random.randrange(20), True
            if times:
                one = model.new(n)
                works = one != (0, 0)
                if works:
                    model.back(*one)
            got(what, run(what, times, n, H), (n, 1) if works else (0, 0))
        elif what == "deep":
            times, held = random.randrange(80), []
            while len(held) < times and (b := model.new(32)) != (0, 0):
                held.append(b)
            for b in held:
                model.back(*b)
            got(what, run(what, times, H, stack=times), (32 * times, 1) if len(held) == times else (0, 0))
        elif what == "isThereRoom":
            one = model.new(n)
            if one != (0, 0):
                model.back(*one)
            got(what, run(what, n, H), (int(one != (0, 0)), 1))
        elif what == "justSayNo":
            got(what, run(what, n, H), (0, 0))
        elif what == "back":
            del blocks[mine]
            model.back(*mine)
            if run(what, H, *mine)[0] != H:
                sys.exit("The heap moved.")
        elif what == "copy":
            want = model.new(mine[0])
            keep(what, run(what, *mine, H), want, blocks[mine])
        elif what == "twoCopies":
            one = model.new(mine[0])
            two = model.new(mine[0]) if one != (0, 0) else (0, 0)
            for b in one, two:
                if b != (0, 0):
                    model.back(*b)
            got(what, run(what, *mine, H), (1, 1) if two != (0, 0) else (0, 0))
        elif what == "grow":
            data = blocks.pop(mine)
            want = mine if n <= mine[0] else model.new(n)
            if want != mine:
                model.back(*mine)
            keep(what, run(what, *mine, n, H), want, data if want == mine else data + zeros[len(data):])
        elif what == "replace":
            del blocks[mine]
            model.back(*mine)
            want = model.new(n)
            keep(what, run(what, *mine, n, H), want, zeros)
        elif what == "sizeOnly":
            del blocks[mine]
            model.back(*mine)
            got(what, run(what, *mine, H), (mine[0], 1))
        elif what == "readThenFree":
            data = blocks.pop(mine)
            model.back(*mine)
            got(what, run(what, *mine, H), (data[0], 1))
    # Everything goes back, in any order. Then the heap is one free row again.
    for b in random.sample(list(blocks), len(blocks)):
        del blocks[b]
        model.back(*b)
        run("back", H, *b)
    if notes("back", H, first, first + size) != [(first + 8, size - 8)]:
        sys.exit("Something was lost.")
if set(asked) != set(heap_codes) or min(asked.values()) < 100 or not 500 < ran_out < sum(asked.values()) // 2:
    sys.exit(f"That wasn't a good test: {asked}, and memory ran out {ran_out} times.")
print(f"The heap and {len(heap_codes) - 3} functions that ask for memory ({', '.join(f'{n} {len(c)}' for n, (_, c) in heap_codes.items())} bytes): right {sum(asked.values())} times "
      f"on this chip. Memory ran out in {ran_out} of them, and nothing was lost.")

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
