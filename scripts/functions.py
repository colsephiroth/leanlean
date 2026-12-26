"""What the compiled functions from `Tests/` should do, written once more by hand, and a run of each of them. `compare_x86.py` and `compare_arm.py` both use this."""
import collections
import math
import random
import sys

# Blocks of up to three pages, at this place.
SIZE, BLOCKS = 3 * 4096, 0x7200000000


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


def div(x, y):
    """The way Lean does it."""
    return (x // y, x % y) if y else (0, x)


def digits(n, count):
    return len(str(n)) - 1 + count


def rotate(x, n):
    n %= 64
    return x << n | (x >> (64 - n if n else 0))


def fnv(b):
    out = 0x811c9dc5
    for x in b:
        out = (out ^ x) * 0x01000193 % 2**32
    return out


def on_bytes(a, b):
    out, left = div(a, b)
    return (((a * b + out) ^ ((~a & 255) << b % 8 | (a - b) % 256 >> 3)) - (left & -b)) % 256


A, SMALL = anything, lambda: random.randrange(100)
BYTE, HALF = lambda: random.choice([0, 1, 255, random.randrange(256)]), lambda: random.choice([0, 1, 15, 16, 17, 2**63 - 1, random.getrandbits(63), random.getrandbits(20)])
FAR = lambda: random.choice([0, 1, 63, 64, 65, 128, random.randrange(70), random.getrandbits(64)])
# What each function gets, and what the answer is.
ON_NUMBERS = {
    "double": ([A], lambda x: 2 * x), "quadruple": ([A], lambda x: 4 * x), "plusTen": ([A], lambda x: x + 10), "plusMany": ([A], lambda x: x + 2**32 - 1),
    "tripled": ([A], lambda x: 3 * x), "nineTimes": ([A], lambda x: 9 * x), "thirteenTimes": ([A], lambda x: 13 * x),
    "eightyOneTimes": ([A], lambda x: 81 * x), "polynomial": ([A], lambda x: x * x + 5 * x + 1),
    "polynomialTwice": ([A], lambda x: (x * x + 5 * x + 1)**2 + 5 * (x * x + 5 * x + 1) + 1), "square": ([A], lambda x: x * x),
    "addThree": ([A] * 3, lambda x, y, z: x + y + z), "addEight": ([A] * 8, lambda *xs: sum(xs)),
    "minusEach": ([A] * 8, lambda x, *xs: x - sum(xs)),
    "callsWithEight": ([A], lambda x: 2 * x + 7 - sum(x + i for i in range(7))), "sixNumbers": ([A] * 6, lambda a, b, c, d, e, f: a - b + c - d + e - f),
    "turnsThemAround": ([A] * 6, lambda a, b, c, d, e, f: f - e + d - c + b), "larger": ([A] * 2, max), "inOrder": ([A] * 2, lambda x, y: (min(x, y), max(x, y))),
    "describe": ([A], lambda x: 10 if x == 0 else 20 if x == 1 else x - 1), "isLetter": ([lambda: random.randrange(256)], lambda c: chr(c).isascii() and chr(c).isalpha()),
    "gcd": ([lambda: random.randrange(5000)] * 2, math.gcd), "countDown": ([lambda: random.randrange(5000), A], lambda x, steps: x + steps),
    "product": ([A] * 2, lambda x, y: x * y), "factorial": ([SMALL], math.factorial), "sumTo": ([SMALL], lambda n: n * (n + 1) // 2), "fib": ([lambda: random.randrange(18)], fib),
    "sumBoth": ([SMALL] * 2, lambda m, n: max(m, n) * (max(m, n) + 1) // 2), "firstFew": ([A, A], first_few)}
# The ones that multiply, divide and work with bits. Lean's own answers for dividing by zero and for moving bits too far are here once more.
MORE_NUMBERS = {
    "triple": ([A], lambda x: 3 * x), "area": ([A] * 2, lambda x, y: x * y), "divide": ([A] * 2, div), "average": ([HALF] * 2, lambda a, b: (a + b) // 2),
    "roundUp": ([HALF], lambda n: -(-n // 16) * 16), "euclid": ([A] * 2, math.gcd), "digits": ([A] * 2, digits), "power": ([A] * 3, lambda x, n, y: pow(x, n, 2**64) * y),
    "blend": ([A] * 3, lambda m, x, y: x & m | y & ~m), "rotate": ([A, FAR], rotate), "ones": ([A], lambda x: bin(x).count("1")),
    "bytes": ([BYTE] * 2, on_bytes), "hexDigit": ([BYTE], lambda x: ord(f"{x % 16:x}")), "shiftRight": ([A, FAR], lambda a, n: a >> min(n, 64)),
    "shiftBoth": ([A, FAR], lambda a, n: ((a << min(n, 64)) % 2**64, a >> min(n, 64))), "natBits": ([A] * 2, lambda a, b: div(a, b)[0] & b),
    "natMix": ([A] * 2, lambda a, b: (a ^ b) * a + ((a | b) << 5))}
ON_NUMBERS.update(MORE_NUMBERS)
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
LOOKS = {"byteAt": (1, lambda b: (random.randrange(len(b)),), lambda b, i: b[i]), "first": (1, nothing, lambda b: b[0]), "sumOfThree": (3, nothing, lambda b: b[0] + b[1] + b[2]), "lengthOf": (0, nothing, len),
         "lendsItOn": (2, nothing, lambda b: b[0] + 3 * b[1]), "checksum": (0, nothing, lambda b: sum(b) % 256), "checksumToo": (0, nothing, lambda b: sum(b) % 256),
         "byteOr": (0, lambda b: (random.choice([0, len(b) - 1, len(b), anything()]) % 2**64, *a_byte(b)), lambda b, i, other: b[i] if i < len(b) else other),
         "total": (0, lambda b: (anything(), random.randrange(len(b) + 2)), lambda b, start, i: start + sum(b[i:])),
         "twoBytes": (2, nothing, lambda b: b[0] + 256 * b[1]), "fnv": (0, nothing, fnv), "totalFor": (0, nothing, sum), "countFirst": (1, nothing, lambda b: b.count(b[0]))}
ON_A_BYTE = {"raise", "isRaised"}
ON_TWO_BLOCKS = {"copyByte", "equal", "dots", "dotted"}


def number(answer, want):
    """Only one register counts, unless the answer is two numbers."""
    return answer == want if isinstance(want, tuple) else answer[0] == want % 2**64


def check(codes, without, call, blocks_memory, same_memory, on):
    """Every function, 300 times each, except for the ones in `without`, which have no code for this chip. `call` calls the code with these numbers and comes back with the two registers for the answer. `blocks_memory` is what should be in
    memory at `BLOCKS`, and `same_memory` compares."""
    if set(codes) | without != set(ON_NUMBERS) | set(CHANGES) | set(LOOKS) | ON_A_BYTE | ON_TWO_BLOCKS or set(codes) & without:
        sys.exit("The compiled functions aren't the ones that this script knows.")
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
                        blocks_memory[place2:place2 + other] = blocks_memory[place:place + size]
                        if random.random() < 0.5:
                            blocks_memory[place2 + random.randrange(other)] ^= 1
                    same = blocks_memory[place:place + size] == blocks_memory[place2:place2 + other]
                    right = number(call(name, stack, code, size, BLOCKS + place, other, BLOCKS + place2), same)
                elif name != "copyByte":
                    n = [random.randint(0, min(size, other))] if name == "dots" else []
                    both = zip(blocks_memory[place:place + (n or [size])[0]], blocks_memory[place2:place2 + (n or [other])[0]])
                    right = number(call(name, stack, code, size, BLOCKS + place, other, BLOCKS + place2, *n), sum(x * y for x, y in both))
                else:
                    i, j = random.choice([0, size - 1]), random.choice([0, other - 1])
                    right = call(name, stack, code, size, BLOCKS + place, other, BLOCKS + place2, i, j) == (other, BLOCKS + place2)
                    changed = {place2 + j: blocks_memory[place + i]}
            else:
                # Blocks of any size at any place, often right up against the end of memory.
                least, more, what = (1, nothing, None) if name in ON_A_BYTE else CHANGES.get(name) or LOOKS[name]
                size = random.choice([least, random.randint(least, SIZE)])
                place = random.choice([0, SIZE - size, random.randint(0, SIZE - size)])
                block, address = bytes(blocks_memory[place:place + size]), BLOCKS + place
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
                blocks_memory[i] = v
            if not right:
                sys.exit(f"{name} gave a wrong answer.")
            same_memory(name)
    print(f"{len(codes)} compiled functions ({', '.join(f'{n} {len(c)}' for n, (_, c) in codes.items())} bytes): right 300 times each {on}.")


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


def notes(data, name, head, first, last):
    """What the notes in memory say is free."""
    word = lambda a: int.from_bytes(data[a - BLOCKS:a - BLOCKS + 8], "little")
    rows, at_ = [], word(head)
    while at_ != 0:
        if not first <= at_ <= last - 16 or len(rows) > SIZE // 16:
            sys.exit(f"After {name}, the notes in the heap make no sense.")
        rows.append((at_, word(at_ + 8)))
        at_ = word(at_)
    return rows


def check_heap(heap_codes, call, blocks_memory, now, same_memory, on):
    """The same for the heap and the functions that use it. `now` reads what's really in memory at `BLOCKS`."""
    ran_out, asked = 0, collections.Counter()
    for _ in range(150):
        size = random.choice([24, 40, 64, 100, random.randint(24, 400), random.randint(24, SIZE), SIZE])
        first = BLOCKS + random.choice([0, SIZE - size, random.randint(0, SIZE - size)])
        # Blocks that somebody has: where, and what's in them. Right in the heap, or anywhere outside.
        blocks, model = {}, None

        def run(name, *args, stack=0):
            """Call it, and then look at everything: only the heap's free rows may have changed, and the blocks that this function got to keep."""
            stacks, code = heap_codes[name]
            before = bytes(blocks_memory)
            answer = call(name, stacks[stack], code, *args)
            blocks_memory[:] = now()
            same_memory(name)
            outside = lambda d: d[:first - BLOCKS] + d[first - BLOCKS + size:]
            if outside(before) != outside(bytes(blocks_memory)):
                sys.exit(f"{name} changed something outside of the heap.")
            for (n, a), data in blocks.items():
                if blocks_memory[a - BLOCKS:a - BLOCKS + n] != data:
                    sys.exit(f"{name} changed a block that isn't its own.")
            if notes(blocks_memory, name, model.head, first, first + size) != model.free:
                sys.exit(f"After {name}, the heap has {notes(blocks_memory, name, model.head, first, first + size)}, and it should have {model.free}.")
            asked[name] += 1
            return answer

        def keep(name, answer, want, data):
            nonlocal ran_out
            if answer != want:
                sys.exit(f"{name} answered {answer}, and it should have been {want}.")
            if want == (0, 0):
                ran_out += 1
            elif bytes(blocks_memory[want[1] - BLOCKS:sum(want) - BLOCKS]) != bytes(data):
                sys.exit(f"{name} gave back the wrong bytes.")
            else:
                blocks[want] = bytes(data)

        def got(name, answer, want):
            nonlocal ran_out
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
        if notes(blocks_memory, "back", H, first, first + size) != [(first + 8, size - 8)]:
            sys.exit("Something was lost.")
    if set(asked) != set(heap_codes) or min(asked.values()) < 100 or not 500 < ran_out < sum(asked.values()) // 2:
        sys.exit(f"That wasn't a good test: {asked}, and memory ran out {ran_out} times.")
    print(f"The heap and {len(heap_codes) - 3} functions that ask for memory ({', '.join(f'{n} {len(c)}' for n, (_, c) in heap_codes.items())} bytes): right {sum(asked.values())} times "
          f"{on}. Memory ran out in {ran_out} of them, and nothing was lost.")
