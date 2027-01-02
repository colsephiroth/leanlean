"""What the compiled functions from `Tests/` should do, written once more by hand, and a run of each of them. `compare_x86.py` and `compare_arm.py` both use this."""
import collections
import decimal
import functools
import itertools
import json
import math
import random
import re
import struct
import sys

# Blocks of up to three pages, at this place.
SIZE, BLOCKS = 3 * 4096, 0x7200000000


def anything():
    return random.choice([0, 1, 2**63 - 1, 2**63, 2**64 - 1, random.randrange(12), random.getrandbits(64), random.getrandbits(64)])


def a_nat():
    """A `Nat` of any size, often right where one more word is needed."""
    k = random.choice([1, 1, 2, 2, 3, 5, 12])
    return random.choice([2**63, 2**63 - 1, 2**(64 * k) - 1, 2**(64 * k), 2**(64 * k) + random.randrange(9), random.getrandbits(64 * k), random.getrandbits(64 * k - 1) << 1 | 1])


def an_int():
    """An `Int` of any size, often a small one or one right where it stops to fit in a word or in a register."""
    near = random.randrange(-3, 4)
    return random.choice([random.randrange(-6, 9), random.randrange(-2000, 2000), random.randrange(-2**31, 2**31), 2**31 + near, near - 2**31, random.randrange(-2**62, 2**62), 2**63 + near, near - 2**63, a_nat(), -a_nat()])


def share(i, j):
    """How often `j` goes into `i`, and what's left. That's never below 0."""
    left = i % abs(j)
    return (i - left) // j, left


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
EDGE = lambda: random.choice([0, 1, anything(), *(e + d for e in (4095, 4096, 2**31 - 1, 2**31, 2**31 + 1) for d in (-1, 0, 1))])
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
ON_NUMBERS |= {
    "tenth": ([A], lambda x: x // 10), "bigNumber": ([A], lambda x: (x + 0x123456789abcdef0) % 2**64 % 10**12), "eighths": ([A], lambda x: x * 8 % 2**64 // 64 + x % 1024), "nearEdges": ([EDGE], lambda x: ((x + 4095) * 9 + 4096 * 3 + 2**31 - 1) * 3 + 2**31),
    "nearEdgesDown": ([EDGE], lambda x: ((x - 4095) * 9 - 4096 * 3 - 2**31 + 1) * 3 - 2**31), "orThem": ([A], lambda x: ((x | 1) * 3 | 2**31 - 1) * 3 % 2**64 | 2**31),
    "masks": ([A] * 2, lambda x, y: x % 2 + y % 256 * 3 + x % 2**16 * 5 + y % 2**31 * 7 + x % 2**32 * 9 + (y & 6) * 11 + (x & 2**31) * 13),
    "moves": ([A] * 2, lambda x, y: (x * 2 % 2**64 ^ y >> 63) + (y << 63 & 2**63 ^ x >> 1) + (x << 17) + (y >> 40)),
    "between": ([EDGE], lambda x: 0 if x == 0 else 1 + sum(x >= e for e in (4095, 4096, 2**31 - 1, 2**31, 2**31 + 1))),
    "triple": ([A], lambda x: 3 * x), "area": ([A] * 2, lambda x, y: x * y), "divide": ([A] * 2, div), "average": ([HALF] * 2, lambda a, b: (a + b) // 2),
    "roundUp": ([HALF], lambda n: -(-n // 16) * 16), "euclid": ([A] * 2, math.gcd), "Making.commonOf": ([A] * 2, math.gcd), "Making.twice": ([HALF], lambda n: 2 * n), "digits": ([A] * 2, digits), "power": ([A] * 3, lambda x, n, y: pow(x, n, 2**64) * y),
    "blend": ([A] * 3, lambda m, x, y: x & m | y & ~m), "rotate": ([A, FAR], rotate), "ones": ([A], lambda x: bin(x).count("1")),
    "bytes": ([BYTE] * 2, on_bytes), "hexDigit": ([BYTE], lambda x: ord(f"{x % 16:x}")), "shiftRight": ([A, FAR], lambda a, n: a >> min(n, 64)),
    "shiftBoth": ([A, FAR], lambda a, n: ((a << min(n, 64)) % 2**64, a >> min(n, 64))), "natBits": ([A] * 2, lambda a, b: div(a, b)[0] & b),
    "natMix": ([A] * 2, lambda a, b: (a ^ b) * a + ((a | b) << 5))}


def wide_work(a, b):
    return ((a + b) * 3 % 2**64 ^ a >> 7) | (b // 5 - (2**64 - 1 - a)) % 2**64 % 9


def cut_up(a):
    return a ^ a % 2**32 ^ a % 2**16 ^ a % 2**8


# The ones that work with a `USize`. On this computer, that has 64 bits.
ON_NUMBERS |= {
    "mapPlace": ([A, lambda: random.choice([2**random.randrange(64), anything()])], lambda h, size: h & size - 1), "wideWork": ([A] * 2, wide_work),
    "wideMoves": ([A, FAR], lambda a, b: (a << b % 64) + (-a % 2**64 >> b % 64) + (a << 3)), "eitherWay": ([A] * 2, lambda a, b: a & b if a < b else (a ^ b) >> 4),
    "cutUp": ([A], cut_up), "fromSmall": ([lambda: random.getrandbits(32), lambda: random.randrange(256)], lambda a, b: a | b)}


def steps(n):
    """How many steps it takes to 1: half of it, or three times it and one more."""
    count = 0
    while n > 1:
        n, count = n // 2 if n % 2 == 0 else 3 * n + 1, count + 1
    return count


def ways_out(n, m):
    i = n
    while i > 1:
        if m and i % m == 5:
            return i * 1000 % 2**64
        i //= 2
        if i == 7:
            break
        i -= i % 2
    return i


# Functions that nobody proved to end. Each of these calls does.
ON_NUMBERS |= {
    "Ending.steps": ([lambda: random.randrange(10**6)], steps), "Ending.gcd": ([A] * 2, math.gcd), "Ending.triangle": ([lambda: random.randrange(40)], lambda n: n * (n + 1) * (n + 2) // 6),
    "Ending.waysOut": ([A, lambda: random.randrange(20)], ways_out), "Ending.stepsFrom": ([lambda: random.randrange(10**6), A], lambda n, count: count + steps(n))}


def ackermann(m, n):
    """The answer, and how many calls there are inside of each other at most."""
    if m == 0:
        return n + 1, 1
    if n == 0:
        y, deep = ackermann(m - 1, 1)
        return y, deep + 1
    x, inner = ackermann(m, n - 1)
    y, deep = ackermann(m - 1, x)
    return y, max(inner, deep) + 1


def next_without(n, m):
    while math.gcd(n, m) != 1:
        n = (n + 1) % 2**64
    return n


def turned_on(a, *xs):
    b, c, d, e, f, g = xs[a.bit_length() % 6:] + xs[:a.bit_length() % 6]
    return (b + 3 * c) % 2**64 ^ (5 * d + 7 * e) % 2**64 ^ (11 * f + 13 * g) % 2**64


# `partial` functions, and what calls one.
ON_NUMBERS |= {
    "Partly.gcd": ([A] * 2, math.gcd), "Partly.gcds": ([A] * 2, lambda a, b: math.gcd(a, b) ^ math.gcd(a // 2, b)), "Partly.ackermann": ([lambda: random.randrange(4)] * 2, lambda m, n: ackermann(m, n)[0]),
    "Partly.nextWithout": ([A, lambda: random.randrange(1, 1000)], next_without), "Partly.turnedOn": ([A] * 7, turned_on)}


def first(x, n):
    return mix(x) if n == 0 else x ^ second(x, n, (x + 1) % 2**64)


def second(x, n, y):
    return 1 if n == 0 else [lambda: first(y, n - 1) * 5 % 2**64, lambda: second(y, n - 1, x), lambda: third(y, n - 1) ^ 1][n % 3]()


def third(x, n):
    return 1 if n == 0 else mix(first(x, n - 1)) % 2**16


def mix(x):
    return x * 5 % 2**64 ^ x >> 7


def zigzag(x, n):
    for _ in range(n):
        x ^= x * 2 % 2**64
    return x


@functools.lru_cache(None)
def hofstadter(female, n):
    """What one of the two answers for `n`, and how many calls there are inside of each other at most."""
    if n == 0:
        return int(female), 1
    x, first = hofstadter(female, n - 1)
    y, then = hofstadter(not female, x)
    return n - y, 1 + max(first, then)


def nested(n, m):
    """A turn of the loop counts as a call inside of the one before."""
    out, turns, most = m, 1, 0
    while n > m:
        n //= 2
        x, inner = nested(n, m + 1)
        out, most, turns = (out + x) % 2**64, max(most, turns + inner), turns + 1
    return out, 1 + max(most, turns)


# Functions that call each other. For the first ones, what gets smaller is an argument.
SMALL = lambda: random.randrange(41)
FEW = lambda: random.randrange(25)


def trade(there, xs, n):
    """`Mutual.there` and `Mutual.back`: eight numbers that trade places on the way."""
    if n == 0:
        return (xs[0] % 1000 * 3 + xs[7] % 1000) if there else (xs[1] % 1000 * 5 + xs[6] % 1000)
    return ((trade(False, xs[1:] + xs[:1], n - 1) + 1) if there else trade(True, xs[::-1], n - 1) * 7) % 2**64


ON_NUMBERS |= {
    "Mutual.there": ([A] * 8 + [FEW], lambda *xs: trade(True, xs[:8], xs[8])), "Mutual.back": ([A] * 8 + [FEW], lambda *xs: trade(False, xs[:8], xs[8])),
    "Mutual.even": ([SMALL], lambda n: int(n % 2 == 0)), "Mutual.odd": ([SMALL], lambda n: n % 2), "Mutual.evens": ([SMALL] * 2, lambda n, m: int(n % 2 == m % 2 == 0)),
    "Mutual.mix": ([A], mix), "Mutual.first": ([A, SMALL], first), "Mutual.second": ([A, SMALL, A], second), "Mutual.third": ([A, SMALL], third), "Mutual.left": ([A, SMALL], zigzag), "Mutual.right": ([A, SMALL], zigzag),
    "Mutual.female": ([lambda: random.randrange(16)], lambda n: hofstadter(True, n)[0]), "Mutual.male": ([lambda: random.randrange(16)], lambda n: hofstadter(False, n)[0]),
    "Mutual.couple": ([lambda: random.randrange(16)], lambda n: hofstadter(True, n)[0] ^ hofstadter(False, n)[0] << 32), "Mutual.nested": ([lambda: random.randrange(200), lambda: random.randrange(12)], lambda n, m: nested(n, m)[0])}
# C with small numbers, and what uses it. C may leave anything in the part of a register that a small number doesn't fill, so here all of the register counts.
SIGNED = lambda x: (x % 256 ^ 128) - 128
ON_NUMBERS |= {
    "upperHalf": ([A], lambda x: 0), "lowByte": ([A], lambda x: x % 2**8), "lowTwo": ([A], lambda x: x % 2**16), "lowFour": ([A], lambda x: x % 2**32), "atMost64": ([HALF] * 2, lambda x, y: x <= y),
    "nextByte": ([BYTE], lambda x: (x + 1) % 256), "withSign": ([BYTE], SIGNED), "lowOnes": ([A], lambda x: x % 2**8 * 3 + x % 2**16 * 5 + x % 2**32 * 7),
    "smallOnes": ([A] * 2, lambda x, y: (x <= y) * 11 + (y + 1) % 256 * 13 + SIGNED(y))}
# The ones whose names say what happens if the answer doesn't fit.
FEW = lambda: random.choice([0, 1, 2, 255, 2**32, 2**32 - 1, random.getrandbits(33), anything()])
# How far to move bits: often close to 64, where it starts again.
PLACES = lambda: random.choice([0, 1, 63, 64, 65, 128, random.randrange(64), anything()])
ON_NUMBERS |= {"Named." + name: f for name, f in {
    "plain": ([A] * 2, lambda x, y: x + y), "adds": ([A] * 2, lambda x, y: x + y), "wraps": ([A] * 3, lambda x, y, z: (x + y) * (x + z)),
    "wrapsByte": ([BYTE] * 2, lambda x, y: (x + y) * (x - y) % 256), "addStops": ([A] * 2, lambda x, y: min(x + y, 2**64 - 1)), "subStops": ([A] * 2, lambda x, y: max(x - y, 0)),
    "mulStops": ([FEW] * 2, lambda x, y: min(x * y, 2**64 - 1)), "addStopsByte": ([BYTE] * 2, lambda x, y: min(x + y, 255)), "mulStopsByte": ([BYTE] * 2, lambda x, y: min(x * y, 255)),
    "addOr": ([A] * 3, lambda x, y, z: x + y if x + y < 2**64 else z), "subOr": ([A] * 3, lambda x, y, z: x - y if y <= x else z),
    "mulOr": ([FEW, FEW, A], lambda x, y, z: x * y if x * y < 2**64 else z), "mulOrByte": ([BYTE] * 3, lambda x, y, z: x * y if x * y < 256 else z),
    **{name: ([A, PLACES], lambda x, y: x << y % 64 ^ x >> y % 64) for name in ["plainMoves", "movesAgain"]}, "movesAgainByte": ([BYTE] * 2, lambda x, y: (x << y % 8) % 256 ^ x >> y % 8),
    "upOr": ([A, PLACES, A], lambda x, y, z: x << y if y < 64 else z), "downOr": ([A, PLACES, A], lambda x, y, z: x >> y if y < 64 else z),
    "downOrByte": ([BYTE] * 3, lambda x, y, z: x >> y if y < 8 else z),
    "divideOr": ([A] * 3, lambda x, y, z: div(x, y) if y else (z, z)), "takeAway": ([A] * 3, lambda a, b, c: a - b if b <= a else c),
    "atLeastZero": ([A] * 2, lambda a, b: max(a - b, 0)), "wellBelow": ([lambda: random.choice([random.randrange(3000), anything()])], lambda a: a - 1085 if a >= 1085 else a), "lastByte": ([A], lambda n: n % 256), "byteOr": ([FEW, BYTE], lambda n, c: n if n < 256 else c)}.items()}
# The ones that use small functions from Lean's library. An answer like less, equal or greater is 0, 1 or 2.
CLOSE = lambda: random.choice([0, 1, 9, 10, 2**63, 2**64 - 1, random.randrange(4), anything()])
which = lambda x, y: (x > y) - (x < y) + 1
ON_NUMBERS |= {"FromLean." + name: f for name, f in {
    "inAddress": ([lambda: random.randrange(256)], lambda c: chr(c).isascii() and (chr(c).isalnum() or chr(c) in "-._~!$&'()*+,;=:@")),
    "atMostNine": ([CLOSE], lambda n: n <= 9), "sameNumber": ([CLOSE] * 2, lambda m, n: m == n), "smaller": ([CLOSE] * 2, lambda m, n: m < n),
    "exclusive": ([CLOSE] * 2, lambda x, y: (x == 0) != (y == 0)), "order": ([CLOSE] * 4, lambda x, y, a, b: which(x, y) if x != y else which(a, b)),
    "isBefore": ([CLOSE] * 2, lambda i, j: i < j), "isSame": ([CLOSE] * 2, lambda i, j: i == j), "inAndOut": ([A], lambda n: n),
    "powerOfTwo": ([FAR], lambda n: 2**n if n < 64 else 0), "salted": ([A], lambda x: x ^ 1723), "topBit": ([A], lambda x: x >> 63)}.items()}
# Letters, as their numbers, and numbers of four bytes and of two.
LETTER = lambda: ord(random.choice(["a", "z", "A", "Z", "0", "9", " ", "\n", "@", "[", "`", "{", chr(random.randrange(128)), chr(random.choice([127, 128, 2047, 2048, 65535, 65536])), chr(random.randrange(0xD800)), chr(random.randrange(0xE000, 0x110000))]))
FOUR = lambda: random.choice([0, 1, 31, 32, 2**31, 2**32 - 1, random.randrange(40), random.getrandbits(32)])
TWO = lambda: random.choice([0, 1, 255, 256, 2**15, 2**16 - 1, random.getrandbits(16)])
ON_NUMBERS |= {"FromLean." + name: f for name, f in {
    "capital": ([LETTER], lambda c: c - 32 if 97 <= c <= 122 else c), "plainLetter": ([LETTER], lambda c: c < 128 and chr(c).isalnum()),
    "between": ([LETTER], lambda c: chr(c) in " \t\r\n"), "bytesOf": ([LETTER], lambda c: len(chr(c).encode())),
    "further": ([LETTER, FOUR], lambda c, k: (c - 97 + k) % 26 + 97 if 97 <= c <= 122 else c),
    "mix": ([FOUR] * 2, lambda x, y: (((x + 3 * y) % 2**32 ^ (x << 5) % 2**32) - y // (x | 1)) % 2**32),
    # Lean moves by the lowest five bits of `k`.
    "turn": ([FOUR] * 2, lambda x, k: (x << k % 32) % 2**32 | x >> (32 - k) % 32), "small": ([TWO] * 2, lambda x, y: (x * y - (x & y)) % 2**16)}.items()}
# Ways to do something that are only a number, and a number whose type has a name of its own.
ON_NUMBERS |= {"FromLean." + name: f for name, f in {
    "oneMore": ([A], lambda x: x + 1), "isThree": ([CLOSE], lambda x: x == 3), "plusDefault": ([A] * 2, lambda i, x: i + x), "Notes.third": ([A], lambda n: n >> 3 & 1)}.items()}
# The ones that ask for more than the type of a number says. They only ever get what they ask for.
PERCENT = lambda: random.randrange(101)
ON_NUMBERS |= {
    "exactChange": ([lambda: random.randrange(2**63, 2**64), lambda: random.getrandbits(63)], lambda paid, price: paid - price),
    "twiceIfSmall": ([lambda: random.choice([999, 1000, random.randrange(2000), anything()])], lambda x: 2 * x if x < 1000 else x),
    "discount": ([lambda: random.randrange(10000), PERCENT], lambda price, off: price * off // 100), "quarterOf": ([PERCENT], lambda p: p // 4),
    "percentAtMost": ([lambda: random.choice([99, 100, 101, SMALL(), anything()])], lambda n: min(n, 100)), "upTo": ([SMALL], lambda n: n)}
# Numbers where something may be missing, and then it's what Lean has as the default.
ON_NUMBERS |= {"Making.Bang.more": ([lambda: random.choice([3, 4, SMALL(), HALF()])], lambda n: n + 1 if n > 3 else 0), "Making.Bang.function": ([lambda: random.choice([0, SMALL(), HALF()]), HALF], lambda n, x: x + n if n else 0)}
# Small ones that others call, or that are here to be compared with something else.
ON_NUMBERS |= {
    "timesItself": ([A], lambda x: x * x), "lowAgain": ([A], lambda x: x % 2**8), "lowByteToo": ([A], lambda x: x % 2**8), "polynomialOnce": ([A], lambda x: x * x + 5 * x + 1), "negative": ([A], lambda x: -x),
    "minusOne": ([A], lambda x: -(x + 1)), "onlyThere": ([A], lambda x: x + 1), "twiceSmall": ([lambda: anything() % 2**63], lambda x: 2 * x), "twiceIfSmall'": ON_NUMBERS["twiceIfSmall"],
    "halfOf": ([PERCENT], lambda p: p // 2), "sumsUp": ([SMALL, A], lambda n, x: x * (n + 1)),
    "two": ([A], lambda x: (x, (x + 1) % 2**64)), "bothOf": ([A], lambda x: (x, x % 2**8)),
    # The type of the answer was written down by hand here, so the word for it isn't the one that Lean has.
    "RefusedNative.light": ([lambda: random.randrange(9)], lambda n: 2 if n < 5 else 0), "RefusedNative.counted": ([A], lambda n: n + 1),
    "RefusedNative.halfOf": ([A], lambda _: 0x3FE0000000000000),
    "RefusedNative.six": ([A], lambda _: 6), "RefusedNative.less": ([A], lambda x: x - 1)}
# Loops in bigger steps. The large ones get to any end in a few turns, and often the next number after the last one doesn't fit in a register.
STEP = lambda: random.choice([2**63, 2**64 - 1, 2**56 + random.getrandbits(56), random.getrandbits(64) | 2**57])
ON_NUMBERS |= {"everyOther": ([SMALL], lambda n: sum(range(0, n, 2))), "sumInSteps": ([A, A, STEP], lambda a, n, s: sum(range(a, n, s))), "howManySteps": ([A, STEP], lambda n, s: len(range(0, n, s)))}
# C that gets its numbers in structures.
SMALL_ONE = lambda: random.randrange(2**8)
ON_NUMBERS |= {
    "addTwo": ([FOUR] * 2, lambda x, y: x + y), "plusFive": ([A], lambda x: x % 2**32 + 5), "lineOf": ([A] * 3, lambda a, b, c: a * b + c),
    "mixed": ([SMALL_ONE, A, TWO, A, lambda: random.randrange(2)], lambda a, b, c, d, e: a + 3 * b + 5 * c + 7 * d + e),
    "structures": ([A] * 2, lambda x, y: x * 3 + y + 200 + 3 * x + 300000 + 7 * y + 1)}
# The ones with many numbers, and the ones that have to remember many.
def weigh(*xs):
    return sum(w * x for w, x in zip((1, 3, 5, 7, 11, 13, 17, 19, 23), xs))


def weigh_most(*xs):
    return weigh(*xs[:7]) + 29 * weigh(*xs[7:14]) + 31 * weigh(*xs[14:])


def in_c(a, b, c, d, e, f, g, h, i, j):
    return weigh(a, b, c, d, e, f, g) % 2**64 ^ (h * i - j) % 2**64


def uses_c(a, b, c, d, e, f, g, h):
    x = in_c(a, b, c, d, e, f, g, h, a ^ c, 9)
    return weigh(a, b, c, d, e, f, g, h, in_c(x, h, g, f, e, d, c, b, a, x))


def go_round(a, b, c, d, e, f, g, h, i, j, n):
    for _ in range(n):
        a, b, c, d, e, f, g, h, i, j = b, a, d, c + e, f ^ a, g, h, j, i, 3 * e
        d, j = d % 2**64, j % 2**64
    return weigh(a, b, c, d, e, f, g, h, i ^ j)


def most_stay(a, b, c, d, e, f, g, h, i, n):
    for _ in range(n):
        b, h, i = (b + h) % 2**64, (i + 1) % 2**64, i
    return weigh(a, b, c, d, e, f, g, h, i)


def goes_down(a, b, c, d, e, f, g, h, n):
    if n == 0:
        return weigh(a, b, c, d, e, f, g ^ h) % 2**64
    x = goes_down(b, c, d, e, f, g, h, a, n - 1)
    return ((goes_down(h, (x + b) % 2**64, a, c, g, e, d, f, n // 2) + x * h) % 2**64 ^ (g - a) % 2**64) % 2**64


def mixed(a, b):
    return (31 * a + b) % 2**64 ^ a >> 7


def remembers(a, b):
    xs = [a, b]
    for _ in range(10):
        xs.append(mixed(*xs[-2:]))
    return weigh(*xs[2:10], xs[10] ^ xs[11])


def remembers_some(a, b, c, d, e, n):
    for _ in range(n):
        f, g, h = mixed(a, b), mixed(c, d), mixed(e, mixed(a, b))
        i = mixed(g, h)
        j = mixed(i, a)
        k = mixed(j, b)
        a, b, c, d, e = ((f + k) % 2**64, g, h ^ i, j, k * c % 2**64) if f < g else (g, f, e, (i + h) % 2**64, d ^ b)
    return weigh(a, b, c, d, e, a, b)


ON_NUMBERS |= {"Many." + name: f for name, f in {
    "weighSeven": ([A] * 7, weigh), "weighNine": ([A] * 9, weigh), "weighMost": ([A] * 21, weigh_most), "mixed": ([A] * 2, mixed), "busy": ([A] * 6, lambda a, b, c, d, e, f: div(a, (b + c * d) % 2**64)[0] + div(e, (f + 1) % 2**64)[1]), "lastOfMany": ([A] * 128, lambda *xs: (3 * xs[127] - xs[64]) % 2**64 ^ xs[0]), "remembers": ([A] * 2, remembers),
    "inC": ([A] * 10, in_c), "usesC": ([A] * 8, uses_c),
    "handsOn": ([A] * 9, lambda a, b, c, d, e, f, g, h, i: weigh(i, h, g, f, e, d, c, b, a) - weigh_most(a, a, b, a + b, c, 7, c ^ d, d, e, e, f, f >> 3, g, g, h, h, i, i, 0, a * i, b)),
    "goRound": ([A] * 10 + [SMALL], go_round), "mostStay": ([A] * 9 + [SMALL], most_stay), "goesDown": ([A] * 8 + [lambda: random.randrange(12)], goes_down), "remembersSome": ([A] * 5 + [SMALL], remembers_some)}.items()}
# Numbers with a decimal point, as their 64 bits. Python calculates with the same kind of numbers, but it stops at x / 0 and at the root of -1.
NOT_A_NUMBER = 0x7ff8 << 48


def point(v):
    return struct.unpack("<d", struct.pack("<Q", v))[0]


def its_bits(x):
    """Of all the patterns that aren't a number, Lean only has one."""
    return NOT_A_NUMBER if x != x else struct.unpack("<Q", struct.pack("<d", x))[0]


def over(x, y):
    return x / y if y else math.nan if x == 0 or x != x else math.copysign(math.inf, x) * math.copysign(1, y)


def closest(a, b=1):
    """The number with a decimal point that's closest to a / b. Python rounds that only once, however large the two are."""
    try:
        return a / b
    except OverflowError:
        return math.inf if a > 0 else -math.inf


def read_as(m, below, e):
    if e > 5000:
        return 0.0 if below or m == 0 else math.inf
    return closest(m, 10**e) if below else closest(m * 10**e)


def near_the_middle():
    """A whole number of any size, often one that's right between two with a decimal point, or next to that."""
    behind = random.choice([0, 1, 2, 11, 12, 64, 75, 128, random.randrange(1100), 970, 971, 972])
    first = random.choice([2**52, 2**53 - 1, random.getrandbits(52) | 2**52])
    return max(0, (first << behind) + random.choice([0, 1, -1, 2**behind // 2, 2**behind // 2 + 1, 2**behind // 2 - 1, random.getrandbits(behind) if behind else 0]))


def root(x):
    return math.sqrt(x) if x >= 0 else math.nan


def far(x, y):
    return root(x * x + y * y)


def larger_root(a, b, c):
    d = b * b - 4 * a * c
    return math.nan if d < 0 else over(-b + root(d), 2 * a)


def better(a, guess, n):
    for _ in range(n):
        guess = (guess + over(a, guess)) / 2
    return guess


def whole(bits):
    """The whole number in front of the point, if it has at most this many bits."""
    return lambda x: 0 if math.isnan(x) or x <= 0 else 2**bits - 1 if x >= 2**bits else int(x)


def smaller(x, y):
    return min(x, y, key=lambda v: (v, math.copysign(1, v)))


def larger(x, y):
    return max(x, y, key=lambda v: (v, math.copysign(1, v)))


def one_of(which, none_wins):
    """The smaller or the larger one. If one of them isn't a number, that's the answer, or the other one is."""
    def pick(x, y):
        if math.isnan(x) or math.isnan(y):
            return math.nan if none_wins else y if math.isnan(x) else x
        return which(x, y)
    return pick


def rounded_to(how):
    """`floor`, `ceil` or `round`, for any number: 0 keeps its sign, and so does what isn't a number or has no end."""
    return lambda x: math.copysign(float(how(x)), x) if math.isfinite(x) else x


# π · 2^1400, from 16 · atan(1/5) - 4 · atan(1/239).
DEEP = 1400
def atan_of(n):
    total, term, k = 0, (1 << DEEP + 20) // n, 1
    while term:
        total, term, k = total + (term // k if k % 4 == 1 else -(term // k)), term // (n * n), k + 2
    return total
PI = (16 * atan_of(5) - 4 * atan_of(239)) >> 20


def turned(x, ahead):
    """The sine of x, or of x and a quarter of a turn: the number with a decimal point that's closest to it. Python's own asks the C library, and that one is sometimes off by one in the last bit."""
    if not math.isfinite(x):
        return math.nan
    # Below 2⁻²⁷, x³ / 6 is less than half of the last bit of x, and x² / 2 is less than a quarter of the last one of 1.
    if abs(x) < 2**-27:
        return 1.0 if ahead else x
    n, d = x.as_integer_ratio()
    quarters, rest = divmod((n << DEEP) // d, PI // 2)
    quarters, rest = (quarters + ahead) % 4, rest >> DEEP - 300
    # With so few turns behind it, a sine that's close to 0 still has all of its bits.
    if quarters % 2:
        rest = (PI // 2 >> DEEP - 300) - rest
    total, term, k = 0, rest, 1
    while term:
        total, term, k = total + term, -(term * rest >> 300) * rest // ((k + 1) * (k + 2)) >> 300, k + 2
        if term == -1:
            break
    return (-total if quarters > 1 else total) / 2**300


EXACTLY = decimal.Context(prec=60, Emax=10**9, Emin=-10**9)
LN2 = EXACTLY.ln(decimal.Decimal(2))


def doublings(x, what):
    """The logarithm of x: the number with a decimal point that's closest to it. This works with 60 digits, and `float` rounds those once."""
    if x == 0:
        return -math.inf
    if not 0 < x < math.inf:
        return x if x > 0 else math.nan
    half, k = math.frexp(x)
    return float(k - 1) if what == "log2" and half == 0.5 else float(EXACTLY.divide(EXACTLY.ln(decimal.Decimal(x)), LN2) if what == "log2" else getattr(EXACTLY, what)(decimal.Decimal(x)))


def growing(x, doubled):
    """eˣ or 2ˣ, as close as it gets."""
    if math.isnan(x) or abs(x) > 2000:
        return 0.0 if x < 0 else abs(x) * math.inf
    if doubled and x == int(x):
        return math.ldexp(1.0, int(x)) if x < 1024 else math.inf
    return float(EXACTLY.exp(EXACTLY.multiply(decimal.Decimal(x), LN2) if doubled else decimal.Decimal(x)))


def letter_of(v, k):
    s = in_words(v)
    return ord(s[k]) if k < len(s) else 2**32 - 1


def in_words(v):
    """A number as Lean writes it."""
    return "NaN" if point(v) != point(v) else f"{point(v):f}"


def wave(x):
    """The C for `Tests.Points.wave` once more, step by step. Every step rounds the same way, so it has to be the same down to the last bit."""
    if not abs(x) < 1e6:
        return x - x
    n = int(x * 0.6366197723675814 + (-0.5 if x < 0 else 0.5))
    r = x - n * 1.5707963267341256 - n * 6.077100506303966e-11 - n * 2.0222662487959506e-21
    total = 0.0
    for t in reversed(EVEN if n & 1 else ODD):
        total = total * (r * r) + t
    total = 1 + r * r * total if n & 1 else r + r * r * r * total
    return -total if n & 2 else total


ODD = [-0.16666666666666666, 0.008333333333333333, -0.0001984126984126984, 2.7557319223985893e-06, -2.505210838544172e-08, 1.6059043836821613e-10, -7.647163731819816e-13, 2.8114572543455206e-15]
EVEN = [-0.5, 0.041666666666666664, -0.001388888888888889, 2.48015873015873e-05, -2.755731922398589e-07, 2.08767569878681e-09, -1.1470745597729725e-11, 4.779477332387385e-14]


def mandelbrot(cx, cy, x, y, left):
    done = 0
    while done < left and not 2 < far(x, y):
        x, y = x * x - y * y + cx, 2 * x * y + cy
        done += 1
    return done


def on_points(names, functions):
    """`functions` work with the numbers themselves, and the code gets and gives their bits. In the lists, P, CROSSING, TURN, EXPONENT and AMOUNT stand for such a number."""
    def with_bits(gets, what):
        def on_bits(*args):
            out = what(*(point(a) if g in (P, CROSSING, TURN, EXPONENT, AMOUNT) else a for g, a in zip(gets, args)))
            return its_bits(out) if isinstance(out, float) else out
        return gets, on_bits
    return {names + name: with_bits(*f) for name, f in functions.items()}


# Where something special happens: the smallest numbers, the largest ones, the next ones to 1, and where every number is a whole one.
SPECIAL = [0, 1, 2, 2**52 - 1, 2**52, 0x3ca << 52, 0x3cb << 52, 0x3fe << 52, (0x3ff << 52) - 1, 0x3ff << 52, (0x3ff << 52) + 1, 0x400 << 52, 0x433 << 52, (0x434 << 52) - 1, 0x7fe << 52, (0x7ff << 52) - 1, 0x7ff << 52]
NUMBER = lambda: random.choice([random.choice(SPECIAL), random.randrange(0x3fd << 52, 0x402 << 52), random.randrange(0x7ff << 52)]) | random.choice([0, 2**63])
P = lambda: NUMBER() if random.randrange(20) else NOT_A_NUMBER
# These bits can be any of the patterns that aren't a number.
PATTERN = lambda: random.choice([P(), (0x7ff << 52) + 1, 2**63 - 1, 2**64 - 1, (0xfff8 << 48), random.getrandbits(64)])
NEAR = lambda: its_bits(random.uniform(-2, 2))
# A whole number with a bit at `top`, and the bits that a number with a decimal point has no room for are just at, below or above the half.
ANY_WHOLE = lambda: random.choice([anything(), random.getrandbits(random.randrange(1, 65)), 2**64 - 1 - random.randrange(3000), 2**63 + random.randrange(-3000, 3000),
                               (random.getrandbits(53) | 2**52) * 2**11 + 2**10 + random.randrange(-1, 2)]) % 2**64
# Near the numbers where a whole one of 8, 16, 32 or 64 bits ends, with every number of bits behind the point.
CROSSING = lambda: random.choice([P(), random.randrange(0x3fe << 52, 0x440 << 52), random.choice([its_bits(2.0**e) for e in (0, 8, 16, 32, 52, 53, 63, 64)]) + random.randrange(-3, 4), its_bits(random.uniform(0, 300))])
# Angles, also close to a multiple of π / 2.
TURN = lambda: random.choice([P(), its_bits(random.uniform(-10, 10)), its_bits(random.uniform(-1.1e6, 1.1e6)), its_bits(random.randrange(-3000, 3000) * math.pi / 2), random.randrange(0x3e0 << 52, 0x3ff << 52)])
# How often something doubles: also right next to 0, and where the answer gets too large or too small for a number with a decimal point.
EXPONENT = lambda: random.choice([P(), its_bits(random.uniform(-760, 720)), its_bits(random.uniform(-1100, 1030)), its_bits(float(random.randrange(-1080, 1030))), random.randrange(0x3c0 << 52, 0x3ff << 52) | random.choice([0, 2**63]),
                               its_bits(random.choice([709.782712893384, -745.1332191019411, 1024.0, -1022.0, -1074.0, -1075.0])) + random.randrange(-3, 4)])
# Any size, and a lot of them close to 1. The logarithm of 1 is 0, so there the first digits cancel out.
AMOUNT = lambda: random.choice([P(), random.randrange(0x7ff << 52), (0x3ff << 52) + random.randrange(-2**random.randrange(1, 52), 2**random.randrange(1, 52)), its_bits(10.0**random.randrange(-30, 30)), its_bits(2.0**random.randrange(-1074, 1024)),
                                random.randrange(2**random.randrange(1, 53))])
POWERS = {"log2": ([AMOUNT], lambda x: doublings(x, "log2")), "log": ([AMOUNT], lambda x: doublings(x, "ln")), "log10": ([AMOUNT], lambda x: doublings(x, "log10")), "exp2": ([EXPONENT], lambda x: growing(x, True)), "exp": ([EXPONENT], lambda x: growing(x, False))}
ON_NUMBERS |= on_points("Float.", POWERS)
ON_NUMBERS |= on_points("Points.", dict(zip(("inTwos", "inEs", "inTens", "doubled", "grown"), POWERS.values())))
ON_NUMBERS |= on_points("Float.", {
    "floor": ([CROSSING], rounded_to(math.floor)), "ceil": ([CROSSING], rounded_to(math.ceil)), "round": ([CROSSING], rounded_to(lambda x: int(abs(x)) + (abs(x) % 1 >= 0.5))), "sin": ([TURN], lambda x: turned(x, 0)), "cos": ([TURN], lambda x: turned(x, 1)),
    "add": ([P] * 2, lambda x, y: x + y), "sub": ([P] * 2, lambda x, y: x - y), "mul": ([P] * 2, lambda x, y: x * y), "div": ([P] * 2, over), "sqrt": ([P], root),
    "lt": ([P] * 2, lambda x, y: x < y), "le": ([P] * 2, lambda x, y: x <= y), "beq": ([P] * 2, lambda x, y: x == y), "ofNat": ([ANY_WHOLE], float),
    "minimum": ([P] * 2, one_of(smaller, True)), "maximum": ([P] * 2, one_of(larger, True)), "minimumNumber": ([P] * 2, one_of(smaller, False)), "maximumNumber": ([P] * 2, one_of(larger, False)),
    "toUInt64": ([CROSSING], whole(64)), "toUInt32": ([CROSSING], whole(32)), "toUInt16": ([CROSSING], whole(16)), "toUInt8": ([CROSSING], whole(8))})
ON_NUMBERS |= {"Point.letterOf": ([CROSSING, lambda: random.choice([random.randrange(12), random.randrange(330), anything()])], letter_of), "Point.fromSigned": ([ANY_WHOLE], lambda n: its_bits(float(n - 2**64 if n >> 63 else n))), "UInt64.toFloat": ON_NUMBERS["Float.ofNat"], "UInt32.toFloat": ([FOUR], lambda n: its_bits(float(n))), "UInt16.toFloat": ([TWO], lambda n: its_bits(float(n))), "UInt8.toFloat": ([BYTE], lambda n: its_bits(float(n)))}
ON_NUMBERS["Points.letterIn"] = ON_NUMBERS["Point.letterOf"]
ON_NUMBERS |= on_points("Points.", {
    "down": ([CROSSING], rounded_to(math.floor)), "up": ([CROSSING], rounded_to(math.ceil)), "nearest": ([CROSSING], rounded_to(lambda x: int(abs(x)) + (abs(x) % 1 >= 0.5))), "sine": ([TURN], lambda x: turned(x, 0)), "cosine": ([TURN], lambda x: turned(x, 1)),
    "downTo": ([P, CROSSING], lambda step, x: rounded_to(math.floor)(over(x, step)) * step), "wave": ([TURN], wave), "above": ([TURN], lambda m: 0.5 - 0.5 * wave(m * 0.10471975511965977)), "waveTwice": ([TURN], lambda x: wave(wave(x))),
    "other": ([P], lambda x: x - x * x * x / 6), "others": ([P], lambda x: x - x * x * x / 6), "turned": ([P] * 2, lambda x, y: -x + y), "turnedTwice": ([P] * 2, lambda x, y: -(-x + y) + x),
    "sum": ([P] * 2, lambda x, y: x + y), "minus": ([P] * 2, lambda x, y: x - y), "times": ([P] * 2, lambda x, y: x * y), "over": ([P] * 2, over), "root": ([P], root),
    "isBelow": ([P] * 2, lambda x, y: x < y), "isAtMost": ([P] * 2, lambda x, y: x <= y), "isSame": ([P] * 2, lambda x, y: x == y), "isOther": ([P] * 2, lambda x, y: x != y), "isEqual": ([P] * 2, lambda x, y: its_bits(x) == its_bits(y)),
    "opposite": ([P], lambda x: -x), "size": ([P], abs), "isNone": ([P], math.isnan), "isPlain": ([P], math.isfinite), "isEndless": ([P], math.isinf), "bitsOf": ([P], lambda x: x),
    "withBits": ([PATTERN], point), "toFahrenheit": ([P], lambda c: c * 1.8 + 32), "shares": ([P], lambda x: x * 0.1 - 1e-300 + -2.5e10), "endless": ([P], math.isinf), "thirds": ([P], lambda x: x * (1 / 3)), "noneOr": ([P], lambda x: -x),
    "far": ([P] * 2, far), "twice": ([P], lambda x: far(x, x) + far(x, x)), "curve": ([P] * 4, lambda a, b, c, x: (a * x + b) * x + c), "largerRoot": ([P] * 3, larger_root),
    "between": ([P] * 3, lambda low, high, x: low if x < low else high if high < x else x), "better": ([P, P, PERCENT], better), "tenths": ([SMALL], lambda n: functools.reduce(lambda x, _: x + 0.1, range(n), 0.0)),
    "nextX": ([P] * 3, lambda c, x, y: x * x - y * y + c), "nextY": ([P] * 3, lambda c, x, y: 2 * x * y + c), "next": ([P], lambda x: x + 1),
    "ofWhole": ([ANY_WHOLE], float), "ofThirtyTwo": ([FOUR], float), "ofSixteen": ([TWO], float), "ofByte": ([BYTE], float), "ofNat": ([ANY_WHOLE], float), "mean": ([SMALL], lambda n: over(functools.reduce(lambda x, i: x + float(i), range(n), 0.0), float(n))),
    "whole": ([CROSSING], whole(64)), "thirtyTwo": ([CROSSING], whole(32)), "sixteen": ([CROSSING], whole(16)), "byte": ([CROSSING], whole(8)),
    "smaller": ([P] * 2, one_of(smaller, True)), "larger": ([P] * 2, one_of(larger, True)), "smallerNumber": ([P] * 2, one_of(smaller, False)), "largerNumber": ([P] * 2, one_of(larger, False)),
    "percent": ([ANY_WHOLE] * 2, lambda part, all_: whole(8)(over(float(part), float(all_)) * 100 + 0.5)), "wholeRoot": ([FOUR], lambda n: int(math.sqrt(n))),
    "bright": ([BYTE] * 3, lambda r, g, b: int(0.299 * r + 0.587 * g + 0.114 * b))})
ON_NUMBERS["Points.steps"] = [NEAR] * 4 + [lambda: random.randrange(41)], lambda *args: mandelbrot(*map(point, args[:4]), args[4])


# These need so much of the stack that they run on the tall one, after everything else.
TALL = {"roomy": ([A], lambda x: x + 77), "handsLots": ([A], lambda x: 2 * x + 120)}
# How much of the stack, if the claim has the argument in it.
DEPENDS = {"sumTo": lambda n: n, "fib": lambda n: n, "factorial": lambda n: n, "sumBoth": lambda m, n: 100 * m + n, "upTo": lambda n: n, "Points.steps": lambda *args: args[4], "Many.goesDown": lambda *xs: xs[-1], "Partly.ackermann": lambda m, n: -(-ackermann(m, n)[1] // 8)}
DEPENDS |= {"Mutual.there": lambda *xs: -(-xs[-1] // 8), "Mutual.back": lambda *xs: -(-xs[-1] // 8), "Mutual.even": lambda n: -(-n // 8), "Mutual.odd": lambda n: -(-n // 8), "Mutual.evens": lambda n, m: -(-max(n, m) // 8), "Mutual.first": lambda x, n: -(-n // 8), "Mutual.second": lambda x, n, y: -(-n // 8),
            "Mutual.third": lambda x, n: -(-n // 8), "Mutual.left": lambda x, n: -(-n // 8), "Mutual.right": lambda x, n: -(-n // 8), "Mutual.female": lambda n: -(-hofstadter(True, n)[1] // 8), "Mutual.male": lambda n: -(-hofstadter(False, n)[1] // 8),
            "Mutual.couple": lambda n: -(-max(hofstadter(True, n)[1], hofstadter(False, n)[1]) // 8), "Mutual.nested": lambda n, m: -(-nested(n, m)[1] // 8)}


# These only look at the bits of a number with a decimal point. Nobody has described yet how an Arm chip calculates with one, so the others are for x86-64 alone.
ONLY_BITS = {*("Points." + n for n in "opposite size isNone isPlain isEndless isEqual bitsOf withBits noneOr whole thirtyTwo sixteen byte".split()), *(f"Float.toUInt{b}" for b in (8, 16, 32, 64))}
# These call C, and C may use every register for such numbers. All but the ones in the second line also have code for Arm.
C_ON_BOTH = {*("Float." + n for n in "floor ceil round sin cos exp exp2 log log2 log10".split()), "Point.letterOf", *("Points." + n for n in "down up nearest sine cosine inTwos inEs inTens doubled grown wave waveTwice".split()), *("Making." + n for n in ("inWords", "Place.said", "eachDown"))}
C_ON_POINTS = C_ON_BOTH | {"Points." + n for n in "downTo letterIn above other others turned turnedTwice".split()}
# Functions that only have code for one of the two chips. They mostly stand next to a proof about that chip.
ONLY_ARM = {"addEight", "byteAt", "minusEach", "callsWithEight"}
ONLY_X86 = {
    *(n for n in ON_NUMBERS if (n.startswith(("Float.", "Points.", "Point.")) or n.endswith(".toFloat")) and n not in ONLY_BITS | C_ON_BOTH),
    *("Making." + n for n in ("scaled", "meanOf", "tooLarge", "spread", "Place.moved", "weighed", "asFloats", "belowToo", "average", "readAs", "wordLengths", "lowWords")),
    "polynomialOnce", "polynomialTwice", "lowByteToo", "lowAgain", "startOf", "negative", "minusOne", "upperHalf", "onlyThere", "two", "bothOf", "isNothing", "Sizes.fillAll", "Sizes.sevens", "squared", "another",
    "Values.Labeled.get", "Values.Unhashed.isDeep", "Values.howManyHashed", "Values.pairCount", "Values.noMark", "Fresh.twoOfIt", "Making.bothMaps", "Making.halfAndOne", "forget", "leaveIt", "next",
    *("RefusedNative." + n for n in ("light", "counted", "Sized.isEven", "Wide.small", "Sized.any", "Knot.x", "anyInts", "Closed.get", "Pairs.get", "coupleCount", "afterFloat", "halfOf", "six", "less", "Turned.getX", "firstX", "Twig.getX", "Late.getX", "sum"))}


def exactly(codes, known, without, what):
    """Does Lean send just the functions that this script knows, except for the ones in `without`, which have no code for this chip? With one too few, nobody would notice that it never runs."""
    few, many = set(known) - without - set(codes), set(codes) - (set(known) - without)
    if few or many:
        sys.exit(f"The functions {what} aren't the ones that this script knows. Lean doesn't send {sorted(few)}, and the script doesn't expect {sorted(many)}.")


# The kinds of tests, and in the lines from Lean each function has one of these in front.
KINDS = ["code", "heap", "value", "row", "make", "refs", "hand", "act", "new", "algebra", "kept"]


def read_function(kind, parts, found):
    """A line from Lean about one compiled function: its name, how much of the stack it needs, and its code."""
    if kind not in found or parts[0] in found[kind]:
        sys.exit(f"Lean sends {parts[0]}, and there's another one with that name, or it's of a kind that this script doesn't know: {kind}.")
    found[kind][parts[0]] = [int(n) for n in parts[1].split()], *(bytes(int(n) for n in p.split()) for p in parts[2:])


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
    "fillFor": (0, a_byte, lambda b, v: {k: v for k in range(len(b))}), "mark": (1, nothing, lambda b: {0: 7}), "Sizes.mark": (1, nothing, lambda b: {0: 7}),
    "Sizes.fillAll": (0, lambda b: (*a_byte(b), random.randrange(len(b) + 2)), lambda b, v, i: {k: v for k in range(i, len(b))})}
# The same for the ones that only look.
LOOKS = {"startOf": (1, nothing, lambda b: b[0]), "byteAt": (1, lambda b: (random.randrange(len(b)),), lambda b, i: b[i]), "itemAt": (1, lambda b: (random.randrange(len(b)),), lambda b, i: b[i]), "first": (1, nothing, lambda b: b[0]), "sumOfThree": (3, nothing, lambda b: b[0] + b[1] + b[2]), "lengthOf": (0, nothing, len),
         "lendsItOn": (2, nothing, lambda b: b[0] + 3 * b[1]), "checksum": (0, nothing, lambda b: sum(b) % 256), "checksumToo": (0, nothing, lambda b: sum(b) % 256),
         "byteOr": (0, lambda b: (random.choice([0, len(b) - 1, len(b), anything()]) % 2**64, *a_byte(b)), lambda b, i, other: b[i] if i < len(b) else other),
         "total": (0, lambda b: (anything(), random.randrange(len(b) + 2)), lambda b, start, i: start + sum(b[i:])),
         "twoBytes": (2, nothing, lambda b: b[0] + 256 * b[1]), "fnv": (0, nothing, fnv), "everyThird": (0, nothing, lambda b: sum(b[1::3])), "everySoMany": (0, lambda b: (random.choice([1, 2, 3, random.randrange(1, len(b) + 2), STEP()]),), lambda b, s: sum(b[::s])), "totalFor": (0, nothing, sum), "countFirst": (1, nothing, lambda b: b.count(b[0])),
         "peek": (1, nothing, lambda b: b[0]), "isNothing": (0, nothing, lambda b: not b), "sumFrom": (0, lambda b: (random.randrange(len(b) + 2), *a_byte(b)), lambda b, i, start: (start + sum(b[i:])) % 256)}
ON_A_BYTE = {"Flag.raise", "Flag.isRaised"}
ON_TWO_BLOCKS = {"copyByte", "copyInto", "equal", "equalFrom", "dots", "dotted"}
ON_FOUR_BLOCKS = {"Many.fourBytes"}


def number(answer, want):
    """Only one register counts, unless the answer is two numbers."""
    return answer == want if isinstance(want, tuple) else answer[0] == want % 2**64


def check(codes, without, call, blocks_memory, same_memory, on):
    """Every function, 300 times each, except for the ones in `without`, which have no code for this chip. `call` calls the code with these numbers and comes back with the two registers for the answer. `blocks_memory` is what should be in
    memory at `BLOCKS`, and `same_memory` compares."""
    exactly(codes, set(ON_NUMBERS) | set(TALL) | set(CHANGES) | set(LOOKS) | ON_A_BYTE | ON_TWO_BLOCKS | ON_FOUR_BLOCKS, without, "on numbers and blocks")
    codes = {name: code for name, code in codes.items() if name not in TALL}
    for name, (stacks, code) in codes.items():
        for _ in range(300):
            stack, changed = stacks[0], {}
            if name in ON_NUMBERS:
                gets, what = ON_NUMBERS[name]
                args = [g() for g in gets]
                if name in DEPENDS:
                    stack = stacks[DEPENDS[name](*args)]
                right = number(call(name, stack, code, *args), what(*args))
            elif name in ON_FOUR_BLOCKS:
                sizes = [random.randrange(1, 9) for _ in range(4)]
                places = [random.randrange(SIZE - size + 1) for size in sizes]
                i = random.randrange(10)
                bytes_ = [blocks_memory[place + i] if i < size else 1000 for size, place in zip(sizes, places)]
                right = number(call(name, stack, code, *(n for size, place in zip(sizes, places) for n in (size, BLOCKS + place)), i), weigh(*bytes_, i, 0, 1))
            elif name in ON_TWO_BLOCKS:
                # Two blocks, one after the other, often with nothing in between.
                size = random.randint(1, SIZE // 2)
                other = size if name == "equalFrom" else random.choice([size, random.randint(1, SIZE // 2)])
                place, place2 = random.choice([SIZE // 2 - size, 0]), random.choice([SIZE // 2, SIZE - other])
                if name in ("equal", "equalFrom"):
                    if size == other and random.random() < 0.7:
                        blocks_memory[place2:place2 + other] = blocks_memory[place:place + size]
                        if random.random() < 0.5:
                            blocks_memory[place2 + random.randrange(other)] ^= 1
                    start = [random.choice([0, random.randrange(size + 2)])] if name == "equalFrom" else []
                    same = blocks_memory[place:place + size][sum(start):] == blocks_memory[place2:place2 + other][sum(start):]
                    right = number(call(name, stack, code, size, BLOCKS + place, other, BLOCKS + place2, *start), same)
                elif name == "copyInto":
                    i = random.choice([0, random.randrange(size + 2)])
                    right = call(name, stack, code, size, BLOCKS + place, other, BLOCKS + place2, i) == (other, BLOCKS + place2)
                    changed = {place2 + k: blocks_memory[place + k] for k in range(i, min(size, other))}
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
                    right = number(call(name, stack, code, address), block[0] if name == "Flag.isRaised" else address)
                    changed = {place: 1} if name == "Flag.raise" else {}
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


def check_tall(codes, call, same_memory, on):
    """The same for the ones in `TALL`."""
    for name, (gets, what) in TALL.items():
        (stack,), code = codes[name]
        for _ in range(100):
            args = [g() for g in gets]
            if not number(call(name, stack, code, *args), what(*args)):
                sys.exit(f"{name} gave a wrong answer.")
            same_memory(name)
    print(f"{len(TALL)} functions that need a lot of the stack ({', '.join(f'{n} {len(codes[n][1])}' for n in TALL)} bytes): right 100 times {on}.")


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


# The heap itself, and then everything that uses it. One that only needs to know how much it asks for, or one that gets a block that somebody has.
ASKS = ["new", "new", "new", "twoBlocks", "orSmaller", "many", "deep", "fourBlocks", "nineAndHeap", "atMost", "isThereRoom", "justSayNo", "squared", "Sizes.sevens", "Values.block", "Mutual.holdSmall", "Mutual.holdLarge"]
HAS_ONE = ["back", "back", "copy", "twoCopies", "grow", "replace", "sizeOnly", "readThenFree", "another"]
HEAP = {"make", *ASKS, *HAS_ONE}


def check_heap(heap_codes, without, call, blocks_memory, now, same_memory, on):
    """The same for the heap and the functions that use it. `now` reads what's really in memory at `BLOCKS`."""
    ran_out, asked = 0, collections.Counter()
    exactly(heap_codes, HEAP, without, "that ask for memory")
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
            # The list for `Values.block` needs some room outside of the heap.
            what = random.choice([w for w in ASKS + HAS_ONE * (mine is not None) if w in heap_codes and (w != "Values.block" or size < SIZE // 2)])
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
            elif what in ("Mutual.holdSmall", "Mutual.holdLarge"):
                sizes, held = [32 if (i % 2 == 0) == (what == "Mutual.holdSmall") else 48 for i in range(random.randrange(73))], []
                while len(held) < len(sizes) and (b := model.new(sizes[len(held)])) != (0, 0):
                    held.append(b)
                for b in held[::-1]:
                    model.back(*b)
                got(what, run(what, len(sizes), H, stack=-(-len(sizes) // 8)), (sum(sizes), 1) if len(held) == len(sizes) else (0, 0))
            elif what == "fourBlocks":
                held = []
                while len(held) < 4 and (b := model.new(n)) != (0, 0):
                    held.append(b)
                for b in held:
                    model.back(*b)
                got(what, run(what, n, H), (held[2 if held[0][0] < held[1][0] else 3][0], 1) if len(held) == 4 else (0, 0))
            elif what == "nineAndHeap":
                some, want = random.randbytes(8), model.new(n)
                first_, last_ = ((x ^ 3 * y ^ 5 * z ^ 7 * u) % 256 for x, y, z, u in (some[:4], some[4:]))
                keep(what, run(what, *some, n, H), want, bytes([first_, *zeros[1:15], last_, *zeros[16:]]))
            elif what == "isThereRoom":
                one = model.new(n)
                if one != (0, 0):
                    model.back(*one)
                got(what, run(what, n, H), (int(one != (0, 0)), 1))
            elif what == "justSayNo":
                got(what, run(what, n, H), (0, 0))
            elif what == "squared":
                x, want = anything(), model.new(16)
                keep(what, run(what, x, H), want, bytes([x * x % 256]) + bytes(15))
            elif what == "Sizes.sevens":
                want = model.new(n)
                keep(what, run(what, n, H), want, b"\7" * want[0])
            elif what == "Values.block":
                # The bytes come from a list, and that's outside of the heap.
                v, xs = Values(blocks_memory), [random.randrange(256) for _ in range(random.randrange(40))]
                v.used[first - BLOCKS:first - BLOCKS + size] = b"\1" * size
                at_, want = v.list(xs, bare), model.new(n)
                keep(what, run(what, at_, n, H), want, (bytes(xs) + bytes(want[0]))[:want[0]])
            elif what == "another":
                # Nobody needs the first one any more, so that goes back.
                del blocks[mine]
                model.back(*mine)
                want = model.new(16)
                keep(what, run(what, *mine, H), want, bytes(16))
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


# Values the way Lean puts them in memory: what `LeanLayout.lean` says, written once more by hand. A cell can be anywhere in BLOCKS, often right at the end, and everything around it is random. So
# are its first seven boxes, which are Lean's own business: no function may count on them.
NIL = 1


def bare(n):
    """A small number, or a constructor without parts."""
    return 2 * n + 1


# A `USize` has 8 boxes here, but it comes in front of all other numbers. So this is only for the order.
USIZE = 9


def usual(n):
    """There are many ways to write down that a `Float` isn't a number, and Lean only knows this one."""
    return 0x7FF8000000000000 if n % 2**63 > 0x7FF0000000000000 else n


class Bits(int):
    """The bits of a `Float` in a cell. If it isn't a number, they can be any of those, and to Lean they're all the same."""
    def __eq__(self, other):
        return usual(int(self)) == usual(int(other))

    def __ne__(self, other):
        return not self == other

    __hash__ = None


def a_float():
    """Any bits. Often it's not a number, or it's nearly like that."""
    edge = random.choice([0x7FF0000000000000, 0x7FF0000000000001, 0x7FF8000000000000, 0x7FF8000000000001, 0x7FFFFFFFFFFFFFFF, 0x7FEFFFFFFFFFFFFF, 0, 1])
    return Bits(random.choice([edge, edge, anything(), 0x7FF << 52 | random.getrandbits(52)]) | random.getrandbits(1) << 63)


class Values:
    def __init__(self, memory):
        self.memory, self.used, self.last = memory, bytearray(SIZE), True

    def cell(self, tag, links=(), numbers=(), more=b""):
        """`numbers` are pairs of how many boxes and what's in there, in the order in which they were written down. In memory every `USize` comes first, and then the big ones."""
        data = random.randbytes(7) + bytes([tag]) + b"".join(w.to_bytes(8, "little") for w in links)
        data += b"".join(n.to_bytes(8 if s == USIZE else s, "little") for s, n in sorted(numbers, key=lambda x: -x[0])) + more
        n, tries = len(data), 0
        while True:
            at_ = (SIZE - n) // 8 * 8 if self.last else random.randrange((SIZE - n) // 8 + 1) * 8
            self.last, tries = False, tries + 1
            if not any(self.used[at_:at_ + n]):
                break
            if tries > 10000:
                sys.exit("There's no room for this many cells.")
        self.used[at_:at_ + n] = b"\1" * n
        self.memory[at_:at_ + n] = data
        return BLOCKS + at_

    def number(self, x):
        return self.cell(0, (), [(8, x)])

    def list(self, xs, one):
        out = NIL
        for x in reversed([one(x) for x in xs]):
            out = self.cell(1, [x, out])
        return out

    def numbers(self, xs):
        return self.list(xs, self.number)

    def option(self, x, one):
        return NIL if x is None else self.cell(1, [one(x[0])])

    def point(self, small, x, n, color, y, byte):
        # The sixth part in Lean is a proof, and that's gone. Nobody can look at the name, so it can be anything.
        return self.cell(0, [bare(n), anything()], [(1, small), (8, x), (1, color), (8, y), (1, byte)])

    def mixed(self, bright, x, weight, room, y, more):
        return self.cell(0, [anything()], [(1, bright), (8, x), (8, weight), (USIZE, room), (4, random.getrandbits(32)), (8, y), (USIZE, more)])

    def key(self, on, small, letter, half, big):
        return self.cell(0, [anything()], [(1, on), (2, small), (4, letter), (4, half), (8, big)])

    def pixel(self, bright, x, color, next_, y, byte):
        return self.cell(0, [anything(), self.option(next_, self.number)],
                         [(1, bright), (8, x), (4, random.getrandbits(32)), (1, color), (8, y), (2, random.getrandbits(16)), (1, byte)])

    def tree(self, t):
        return NIL if t is None else self.cell(1, [self.tree(t[0]), self.number(t[1]), self.tree(t[2])])

    def shape(self, s):
        kind, *parts = s
        return {"dot": lambda: bare(0), "circle": lambda r: self.cell(1, (), [(8, r)]), "box": lambda w, h: self.cell(2, (), [(8, w), (8, h)]),
                "painted": lambda c, s: self.cell(3, [self.shape(s)], [(1, c)]), "nothing": lambda: bare(4), "two": lambda a, b: self.cell(5, [self.shape(a), self.shape(b)])}[kind](*parts)

    def term(self, t):
        kind, *parts = t
        if kind in ("num", "var"):
            return self.cell(*((0, (), [(8, *parts)]) if kind == "num" else (1, (), [(1, *parts)])))
        return self.cell({"add": 2, "mul": 3, "neg": 4}[kind], [self.term(p) for p in parts])

    def even(self, xs):
        """Pairs of numbers, one in each of the two types."""
        return NIL if not xs else self.cell(1, [self.cell(0, [self.even(xs[1:])], [(8, xs[0][1])])], [(8, xs[0][0])])

    def rose(self, t):
        return self.cell(0, [self.list(t[1], self.rose)], [(8, t[0])])


    def row(self, tag, numbers, data):
        """Something where the parts come one after the other. In front are its numbers, and how much room there is, which nobody may count on. At the end there can be room that nobody uses."""
        size, *more = numbers
        extra = random.choice([0, 0, 1, 7, 20])
        return self.cell(tag, [size, anything(), *more], [], data + random.randbytes(extra))

    def array(self, xs, one):
        return self.row(246, [len(xs)], b"".join(w.to_bytes(8, "little") for w in [one(x) for x in xs]))

    def bytes(self, b):
        return self.row(248, [len(b)], b)

    def text(self, s):
        """The size counts the 0 at the end."""
        b = s.encode() + b"\0"
        return self.row(249, [len(b), len(s)], b)

    def person(self, p):
        name, age, friends = p
        return self.cell(0, [self.text(name), self.array(friends, self.text)], [(8, age)])

    def bush(self, t):
        return self.cell(0, [self.array(t[1], self.bush)], [(8, t[0])])


def tree(items):
    """A tree with everything in order, and where the two sides are never deeper than they have to be."""
    if not items:
        return None
    i = random.randrange(len(items)) if len(items) < 20 else len(items) // 2
    return tree(items[:i]), items[i], tree(items[i + 1:])


def shape(n):
    kind = random.choice(["dot", "circle", "box", "painted", "nothing", "two"] if n else ["dot", "nothing"])
    return kind, *{"circle": lambda: [anything()], "box": lambda: [anything(), anything()], "painted": lambda: [random.randrange(3), shape(n - 1)],
                   "two": lambda: [shape(n - 1), shape(n - 1)]}.get(kind, list)()


def almost(s):
    """The same shape, but one of its numbers is another one, or a part of it is."""
    s, k = list(s), random.randrange(len(s))
    s[k] = s[k] if k == 0 else almost(s[k]) if isinstance(s[k], tuple) else (s[k] + 1) % 3
    return tuple(s)


def term(n):
    kind = random.choice(["num", "var", "add", "mul", "neg"] if n else ["num", "var"])
    return kind, *{"num": lambda: [anything()], "var": lambda: [random.choice([0, 1, 255])], "add": lambda: [term(n - 1), term(n - 1)], "mul": lambda: [term(n - 1), term(n - 1)],
                   "neg": lambda: [term(n - 1)]}[kind]()


def deep(t):
    """How many cells of the same type sit one in another. A cell without another one of its own type is 0 deep."""
    inside = [deep(p) for p in t or () if p is None or isinstance(p, tuple)]
    return 1 + max(inside) if inside else 0


def area(s):
    kind, *p = s
    return {"dot": lambda: 1, "circle": lambda r: 3 * r * r, "box": lambda w, h: w * h, "painted": lambda _, s: area(s), "nothing": lambda: 0, "two": lambda a, b: area(a) + area(b)}[kind](*p)


def evaluate(t, x, y):
    kind, *p = t
    if kind in ("num", "var"):
        return p[0] if kind == "num" else y if p[0] else x
    p = [evaluate(q, x, y) for q in p]
    return p[0] + p[1] if kind == "add" else p[0] * p[1] if kind == "mul" else -p[0]


def longer(xs, ys):
    """What it says in Lean, step by step. That's a strange question to ask, but it uses everything at once."""
    if not xs or not ys:
        return len(xs) > 0
    return not longer(ys[1:], xs[1:]) and len(xs) != len(ys)


VALUES = {
    *("Values." + n for n in (
        "total addUp count member nth everyOther longer longer.sameLength bytes allTrue biggest second first both triple firstOfEight dot withEmpty often times pairs fill orElse isThere Color.next Color.isLast Point.sum Point.pick "
        "Pixel.sum Pixel.pick Shape.area Shape.isRed Shape.same Shape.which Tree.sum Tree.has Term.eval Meters.add far Path.length Even.sum Rose.child nothingIn.decided smallAlone.decided sameMaybe.decided "
        "inOrder.decided Mixed.sum Mixed.bits Mixed.pick Mixed.heavy Key.sum Key.isStop Key.which Key.less Key.high Marks.count Marks.width Small.orElse roomOr firstRoom firstWeight secondBits instDecidableEqShape.decEq.decided Hashed.isDeep Hashed.size Coin.isHeads Coin.twice Labeled.get Unhashed.isDeep howManyHashed pairCount").split()),
    *("RefusedNative." + n for n in "Sized.isEven Wide.small Sized.any Knot.x anyInts Closed.get Pairs.get coupleCount afterFloat Turned.getX firstX Twig.getX Late.getX sum".split()), "firstItem", "Making.instDecidableEqChain.decEq.decided"}


def check_values(codes, without, call, blocks_memory, same_memory, on):
    """The same for functions that look at lists and at types of their own, 300 times each. Each one gets values that nobody has seen before, and all of the memory has to stay as it was."""
    word = lambda n=40: [anything() for _ in range(random.choice([0, 1, 2, random.randrange(n)]))]
    few = lambda n=30: [random.randrange(6) for _ in range(random.randrange(n))]
    some = lambda: (anything(),)
    exactly(codes, VALUES, without, "on values")

    def one(name, v):
        """The arguments, the answer, and which claim about the stack it is."""
        x, y = anything(), anything()
        if name in ("total", "addUp", "count", "everyOther", "often", "far", "Path.length"):
            xs = word()
            at_ = v.numbers(xs)
            if name == "often":
                n, total = random.randrange(6), 0
                for i in range(n):
                    total = total * i + sum(xs)
                return [at_, n], total, 0
            return {"total": ([at_], sum(xs), len(xs)), "addUp": ([at_, x], x + sum(xs), 0), "count": ([at_, x], x + len(xs), 0), "everyOther": ([at_, x], x + sum(xs[::2]), 0),
                    "far": ([at_, x], x + sum(xs), 0), "Path.length": ([at_], sum(xs), 0)}[name]
        if name == "member":
            xs = few()
            return [y % 7, v.numbers(xs)], y % 7 in xs, 0
        if name in ("nth", "second", "first"):
            xs = word() or [x] * (name == "first")
            i = {"nth": random.choice([random.randrange(len(xs) + 2), 2**64 - 1]), "second": 1, "first": 0}[name]
            return [v.numbers(xs), *([i] if name == "nth" else []), *([y] if name != "first" else [])], xs[i] if i < len(xs) else y, 0
        if name in ("longer", "longer.sameLength", "both", "dot"):
            xs, ys = word(20), word(20)
            if random.random() < 0.3:
                ys = ys[:len(xs)] + [0] * (len(xs) - len(ys))
            at_, place = v.numbers(xs), v.numbers(ys)
            if name == "dot":
                return [at_, place, x], x + sum(a * b for a, b in zip(xs, ys)), 0
            return [at_, place], {"longer": lambda: longer(xs, ys), "longer.sameLength": lambda: len(xs) == len(ys), "both": lambda: sum(xs) * sum(ys)}[name](), 40 * len(xs) + len(ys) if name != "longer.sameLength" else 0
        if name == "triple":
            lists = [word(20) for _ in range(3)]
            return [*map(v.numbers, lists), x], x + sum(a * b + c for a, b, c in zip(*lists)), 0
        if name == "firstOfEight":
            lists = [random.choice([[], [], word(4)]) for _ in range(8)]
            a, b, c, d, e, f, g, h = lists
            if c or d:
                others = c[1] ^ 4 if len(c) > 1 else x
            else:
                others = e[0] ^ 3 if e else f[0] ^ 2 if f else x
            return [*map(v.numbers, lists), x], a[0] if a else h[0] ^ 1 if h else b[0] - g[0] if b and g else others, 0
        if name == "bytes":
            xs = [random.randrange(256) for _ in word()]
            return [v.list(xs, bare), x], x + sum(xs), 0
        if name == "allTrue":
            xs = [random.random() < 0.9 for _ in word(8)]
            return [v.list(xs, bare)], all(xs), 0
        if name == "biggest":
            xs = [anything() % 2**63 for _ in word()]
            return [v.list(xs, bare), x], max([x, *xs]), 0
        if name == "withEmpty":
            xs, more = word(), random.randrange(2)
            return [v.numbers(xs), more], 1 + sum(xs) * more, 0
        if name == "times":
            return [v.cell(0, [v.number(x), v.number(y)])], x * y, 0
        if name == "pairs":
            xs = [(anything(), anything()) for _ in word()]
            return [v.list(xs, lambda p: v.cell(0, [v.number(p[0]), v.number(p[1])])), x], x + sum(a * b for a, b in xs), 0
        if name in ("orElse", "isThere"):
            o = random.choice([None, some()])
            if name == "orElse":
                return [v.option(o, v.number), y], o[0] if o else y, 0
            o = random.choice([None, (o,)])
            return [v.option(o, lambda p: v.option(p, v.number))], 0 if o is None else 1 if o[0] is None else o[0][0], 0
        if name in ("Color.next", "Color.isLast"):
            c = random.randrange(3)
            return [c], (c + 1) % 3 if name == "Color.next" else c == 2, 0
        if name.startswith("Point"):
            small, n, color, byte = random.randrange(2), y % 2**63, random.randrange(3), random.randrange(256)
            return [v.point(small, x, n, color, y, byte)], x + y if name == "Point.sum" else byte if small else [x, n, y][color], 0
        if name.startswith("Pixel"):
            bright, color, o, byte = random.randrange(2), random.randrange(3), random.choice([None, some()]), random.randrange(256)
            return [v.pixel(bright, x, color, o, y, byte)], x + 3 * y + byte if name == "Pixel.sum" else (o[0] if o else 5) if bright else [x, byte, y][color], 0
        if name.startswith("Mixed"):
            bright, weight, room, more = random.randrange(2), a_float(), anything(), anything()
            return [v.mixed(bright, x, weight, room, y, more)], {"Mixed.sum": x + 3 * y + 5 * room + 7 * more, "Mixed.bits": usual(weight), "Mixed.pick": room if bright else more,
                                                                 "Mixed.heavy": usual(weight) if bright else 0x4004000000000000}[name], 0
        if name.startswith("Key"):
            key = lambda: (random.randrange(2), TWO(), random.choice([ord("."), ord("…"), 0x202E, FOUR() % 0xD800, 0x10FFFF]), FOUR(), anything())
            k, other = key(), key()
            on, small, letter, half, big = k
            # Half of the time, only the last one of the two numbers says which key is less.
            other = random.choice([other, (on, small, letter, random.choice([half, FOUR()]), big)])
            return [v.key(*k), *([v.key(*other)] if name == "Key.less" else [])], {
                "Key.sum": big + 3 * small + 5 * half + 7 * letter, "Key.isStop": letter in (ord("."), ord("…")), "Key.which": letter if on else ord("x"),
                "Key.less": small < other[1] or half < other[3], "Key.high": half >> 16}[name], 0
        if name == "Small.orElse":
            on, half = random.randrange(2), FOUR()
            return [v.cell(0, [], [(4, half), (1, on)]), x], x if on else half, 0
        if name.startswith("Marks"):
            at_, letter, start = NIL, ord("∀"), x
            marks = [random.choice([(random.choice([letter, ord("a"), letter + 1, letter + 256]), FOUR()), (TWO(),)]) for _ in word()]
            for m in reversed(marks):
                at_ = v.cell(3 - len(m), [at_], [(4, m[0]), (4, m[1])] if len(m) == 2 else [(2, m[0])])
            if name == "Marks.count":
                return [letter, x, at_], x + sum(len(m) == 2 and m[0] == letter for m in marks), 0
            for m in marks:
                x = x ^ m[1] if len(m) == 2 else (x + m[0]) % 2**64
            return [start, at_], x, 0
        if name == "roomOr":
            big, rooms = random.randrange(2), word(4)
            return [v.list(rooms, lambda r: v.mixed(0, x, y, r, x, y)), big], rooms[0] if rooms else 70000 * big, 0
        if name == "firstRoom":
            xs = word()
            return [v.numbers(xs), y], xs[0] if xs else y, 0
        if name in ("firstWeight", "secondBits"):
            xs, y = [a_float() for _ in word(5)], usual(a_float())
            return [v.numbers(xs)] + [y] * (name == "firstWeight"), (usual(xs[0]) if xs else y) if name == "firstWeight" else usual(xs[1]) if xs[1:] else 9, 0
        if name in ("instDecidableEqShape.decEq.decided", "Shape.same", "Shape.which"):
            s = shape(random.randrange(6))
            t = random.choice([s, s, almost(s), shape(random.randrange(6))])
            same = s == t
            return [v.shape(s), v.shape(t), *([x, y] if name == "Shape.which" else [])], (x if same else y) if name == "Shape.which" else same, deep(s)
        if name == "nothingIn.decided":
            xs = word(3)
            return [v.numbers(xs)], not xs, 0
        if name == "smallAlone.decided":
            xs, n = word(3), random.choice([x, random.randrange(12)])
            return [n, v.numbers(xs)], n < 10 and not xs, 0
        if name == "sameMaybe.decided":
            a, b = random.choice([None, some()]), random.choice([None, some()])
            b = random.choice([a, b])
            return [v.option(a, v.number), v.option(b, v.number)], a == b, 0
        if name == "inOrder.decided":
            y = random.choice([x, y])
            return [x, y], x <= y, 0
        if name.startswith("Shape"):
            s = shape(random.randrange(6))
            return [v.shape(s)], area(s) if name == "Shape.area" else s[0] == "painted" and s[1] == 0, deep(s) if name == "Shape.area" else 0
        if name.startswith("Tree"):
            items = sorted({anything() if random.random() < 0.5 else random.randrange(20) for _ in word()})
            t, y = tree(items), random.choice(items + [y, 5])
            return ([v.tree(t)], sum(items), deep(t)) if name == "Tree.sum" else ([v.tree(t), y], y in items, 0)
        if name == "Term.eval":
            t = term(random.randrange(6))
            return [x, y, v.term(t)], evaluate(t, x, y), deep(t)
        if name.startswith("Hashed"):
            # The number of nodes comes first, and nobody here has to work it out again.
            is_deep, at_, nodes = False, NIL, 1
            for _ in range(random.randrange(20)):
                is_deep, nodes = random.random() < 0.5, nodes + 1
                at_ = v.cell(1, [at_], [(8, nodes), (1, is_deep)])
            return [at_], nodes if name == "Hashed.size" else is_deep, 0
        if name.startswith("Coin"):
            c = random.randrange(2)
            return [c], 2 * (5 + c) if name == "Coin.twice" else c == 0, 0
        if name == "Meters.add":
            return [x, y], x + y, 0
        if name == "Even.sum":
            xs = [(anything(), anything()) for _ in range(random.randrange(19))]
            return [v.even(xs)], sum(map(sum, xs)), 2 * len(xs)
        if name == "firstItem":
            xs = word() or [x]
            return [v.numbers(xs)], xs[0], 0
        if name == "Labeled.get":
            return [v.cell(0, [anything()], [(8, x)])], x, 0
        if name == "Unhashed.isDeep":
            marks, at_ = [random.randrange(2) for _ in range(random.randrange(9))], NIL
            for deep_ in reversed(marks):
                at_ = v.cell(1, [at_], [(1, deep_)])
            return [at_], marks[0] if marks else 0, 0
        if name in ("howManyHashed", "pairCount"):
            # Nobody looks at what's in this list, so it can be anything.
            xs = word()
            return [v.list(xs, lambda _: anything()), x], x + len(xs), 0
        if name == "Making.instDecidableEqChain.decEq.decided":
            xs, ys = [y % 2**63 for y in word(20)], [y % 2**63 for y in word(20)]
            ys = random.choice([xs, xs, xs[:-1], xs + [0], [*xs[:-1], 5], ys])
            return [v.list(xs, bare), v.list(ys, bare)], xs == ys, len(xs)
        if name == "RefusedNative.sum":
            xs = word()
            return [v.numbers(xs)], sum(xs), len(xs)
        if name.startswith("RefusedNative."):
            n = y % 2**63
            sized = lambda: v.cell(0, [bare(n)], [(8, x)])
            two = lambda _=None: v.cell(0, [], [(8, y), (8, x)])
            turned = lambda p: v.cell(0, [], [(8, p[0]), (8, p[1])])
            at_, want = {
                "Sized.isEven": lambda: (sized(), n % 2 == 0), "Wide.small": lambda: (sized(), x), "Pairs.get": lambda: (v.cell(0, [two()], [(8, x)]), x),
                "Knot.x": lambda: (v.cell(0, [bare(n), v.list(word(3), lambda _: anything())], [(8, x)]), x), "Closed.get": lambda: (v.cell(0, [anything() for _ in range(4)], [(8, x)]), x),
                "Sized.any": lambda: random.choice([(NIL, 0), (v.cell(1, [v.array([0] * 3, lambda _: v.cell(0, [bare(n % 256), sized()]))]), 1)]),
                "anyInts": lambda: (lambda xs: (v.list(xs, lambda i: bare(i % 2**32)), bool(xs)))([random.randrange(-2**31, 2**31) for _ in word(4)]),
                "coupleCount": lambda: (lambda xs: (v.list(xs, two), bool(xs)))(word(4)), "afterFloat": lambda: (v.cell(0, [], [(4, x % 2**32)]), y),
                "Turned.getX": lambda: (turned((x, y)), x), "firstX": lambda: (lambda ps: (v.list(ps, turned), ps[0][0] if ps else 0))([(anything(), anything()) for _ in word(4)]),
                "Twig.getX": lambda: random.choice([lambda: (turned((x, y)), x), lambda: (v.cell(1, [v.list(word(4), lambda _: turned((x, y)))]), 0)])(),
                "Late.getX": lambda: random.choice([(NIL, 0), (turned((x, y)), x)])}[name.removeprefix("RefusedNative.")]()
            return [at_, *([y] if name == "RefusedNative.afterFloat" else [])], want, 0
        if name == "Rose.child":
            more = [(anything(), []) for _ in word(4)]
            return [v.rose((x, more))], more[0][0] if more else x, 0
        sys.exit(f"This script doesn't know {name}.")

    for full, (stacks, code) in codes.items():
        name = full.removeprefix("Values.")
        for _ in range(300):
            blocks_memory[:] = random.randbytes(SIZE)
            v = Values(blocks_memory)
            if name == "fill":
                # This one changes a block of its own, in between all the cells. Only that may be different afterwards.
                xs, size = [random.randrange(256) for _ in word()], random.randrange(200)
                at_ = 8 * random.randrange(SIZE // 16)
                v.used[at_:at_ + size] = b"\1" * size
                i, before = random.randrange(size + 2), v.list(xs, bare)
                right = call(full, stacks[0], code, before, size, BLOCKS + at_, i) == (size, BLOCKS + at_)
                for k, b in enumerate(xs[:max(size - i, 0)]):
                    blocks_memory[at_ + i + k] = b
            else:
                args, want, which = one(name, v)
                right = number(call(full, stacks[which], code, *args), want)
            if not right:
                sys.exit(f"{name} gave a wrong answer.")
            same_memory(name)
    print(f"{len(codes)} functions that look at lists, structures and trees ({', '.join(f'{n} {len(c)}' for n, (_, c) in codes.items())} bytes): right 300 times each {on}.")


# Functions that look at an array or at bytes where something may be missing, and what they answer.
BANGS = {"Bang.at_": lambda xs, i: at(xs, i, 0), "Bang.last": lambda xs, _=0: xs[-1] if xs else 0, "Bang.byte": lambda b, i: at(b, i, 0), "Bang.byteToo": lambda b, i: at(b, i, 0), "Bang.sum": lambda xs, i: sum(xs[:i]) % 2**64}


def check_defaults(cases):
    """What this script calls right where something is missing has to be what Lean's own code answers. Lean ran the same functions, and here's what it said."""
    def read(kind, x):
        if kind[0] == "or error":
            return tuple(x) if isinstance(x, list) else read(kind[1], x)
        if kind[0] == "option":
            return (read(kind[1], x[0]),) if x else None
        if kind[0] == "pair":
            return tuple(map(read, kind[1:], x))
        return [read(kind[1], y) for y in x] if kind[0] in ("list", "array") else x

    for name, args, answer in cases:
        args, answer = json.loads(args), json.loads(answer)
        short = name.split(".", 1)[1]
        if name.startswith("Rows."):
            right = BANGS[short](*args)
        elif name in ON_NUMBERS:
            right = ON_NUMBERS[name][1](*args)
        else:
            gets, gives, what, *_ = MAKES[short]
            args, answer = [read(k, x) for k, x in zip(gets, args)], read(gives, answer)
            right = what(*args)
        if right != answer:
            sys.exit(f"This script says that {name}{tuple(args)} is {right}, and Lean's own code says {answer}.")
    if {name for name, *_ in cases} != {"Rows." + n for n in BANGS} | {"Making." + n for n in MAKES if n.startswith("Bang.")} | {n for n in ON_NUMBERS if n.startswith("Making.Bang.")}:
        sys.exit("There are functions with a default that Lean's own code wasn't asked about.")
    print(f"Functions where something may be missing: in {len(cases)} calls, Lean's own code gives what this script expects of the machine code.")


ROWS = {"Rows." + n for n in (
    "first last get maybe getD lastOr size none? noItems firstOr sum sumByPlace sumFrom poly dot has allBelow anyTrue search biggest sumAll cell deep ages Person.letters Bush.kid Bush.near byteAt byteOr bytes hash sameBytes letters "
    "length isEmpty firstByte letterAt nextPlace startsWithA readNumber often same differ known find").split()} | {"Rows." + n for n in BANGS} | {"isLetterAt"}


def check_rows(codes, without, call, blocks_memory, same_memory, on):
    """The same for functions that look at arrays, bytes and strings."""
    exactly(codes, ROWS, without, "on arrays, bytes and strings")
    word = lambda n=30: [anything() for _ in range(random.choice([0, 1, 2, random.randrange(n)]))]
    data = lambda n=60: random.randbytes(random.choice([0, 1, 2, random.randrange(n)]))
    text = lambda n=8: "".join(random.choice("ab\0zé≤𝔸") for _ in range(random.choice([0, 1, 2, random.randrange(n)])))
    place = lambda xs: random.choice([0, len(xs), max(len(xs), 1) - 1, random.randrange(len(xs) + 2), 2**61, 2**64 - 1])
    person = lambda: (text(), anything(), [text() for _ in range(random.randrange(4))])
    bush = lambda n=2: (anything(), [bush(n - 1) for _ in range(random.randrange(4) if n else 0)])

    def one(name, v):
        """The arguments and the answer."""
        x, y = anything(), anything()
        if name in ("first", "last", "get", "maybe", "getD", "lastOr", "none?", "noItems", "firstOr", "sum", "sumByPlace", "sumFrom", "poly"):
            xs = word() or [x] * (name in ("first", "last"))
            i, a = place(xs), v.array(xs, v.number)
            power = 0
            for z in xs:
                power = power * x + z
            return {"first": ([a], xs[:1]), "last": ([a], xs[-1:]), "get": ([a, i, y], [at(xs, i, y)]), "maybe": ([a, i], [at(xs, i, -1) + 1]), "getD": ([a, i], [at(xs, i, 5)]),
                    "lastOr": ([a, y], [xs[-1] if xs else y]), "none?": ([a], [not xs]), "noItems": ([a], [not xs]), "firstOr": ([a, y], [xs[0] if xs else y]), "sum": ([a], [sum(xs)]), "sumByPlace": ([a], [sum(xs)]),
                    "sumFrom": ([a, i % 2**63, y], [y + sum(xs[i % 2**63:])]), "poly": ([a, x], [power])}[name]
        if name == "size":
            xs = word()
            return [v.array(xs, lambda _: anything())], [len(xs)]
        if name == "dot":
            xs, ys = word(), word()
            return [v.array(xs, v.number), v.array(ys, v.number)], [sum(a * b for a, b in zip(xs, ys))]
        if name in ("has", "allBelow"):
            xs = [random.randrange(9) for _ in word(12)]
            return [v.array(xs, v.number), y % 10], [y % 10 in xs if name == "has" else all(z < y % 10 for z in xs)]
        if name == "anyTrue":
            xs = [random.random() < 0.1 for _ in word()]
            return [v.array(xs, bare)], [any(xs)]
        if name == "search":
            xs = sorted(random.choices([anything() for _ in range(9)], k=len(word())))
            hi = random.randrange(len(xs) + 1)
            lo = random.randrange(hi + 1)
            y = random.choice(xs + [y])
            return [v.array(xs, v.number), y, lo, hi], [next((i for i in range(lo, hi) if y <= xs[i]), hi)]
        if name == "biggest":
            xs = [z % 2**63 for z in word()]
            return [v.array(xs, bare)], [max(xs, default=0)]
        if name == "sumAll":
            xs = [word(5) for _ in word(5)]
            return [v.array(xs, lambda ys: v.array(ys, v.number))], [sum(map(sum, xs))]
        if name == "cell":
            xs = [data(9) for _ in word(9)]
            i = place(xs)
            j = place(xs[i] if i < len(xs) else xs)
            return [v.array(xs, lambda ys: v.array(ys, bare)), i, j], [at(xs[i], j, 1) if i < len(xs) else 2]
        if name == "deep":
            xs = [[word(4) for _ in word(4)] for _ in word(4)]
            return [v.array(xs, lambda ys: v.list(ys, lambda zs: v.array(zs, v.number)))], [2 if not xs else len(xs[0][0]) if xs[0] else 1]
        if name in ("ages", "Person.letters"):
            if name == "ages":
                xs = [person() for _ in word(6)]
                return [v.array(xs, v.person)], [sum(p[1] for p in xs)]
            p = person()
            return [v.person(p)], [len(p[0]) + sum(map(len, p[2]))]
        if name in ("Bush.kid", "Bush.near"):
            t = bush()
            i = place(t[1])
            if name == "Bush.near":
                return [v.bush(t)], [t[0] + sum(k[0] for k in t[1])]
            return [v.bush(t), i], [t[1][i][0] + len(t[1][i][1]) if i < len(t[1]) else t[0]]
        if name in ("byteAt", "byteOr", "bytes", "hash"):
            b = data()
            i, h, a = place(b), y, v.bytes(b)
            for z in b:
                h = (h ^ z) * 435 % 2**64
            return {"byteAt": ([a, i], [at(b, i, 0)]), "byteOr": ([a, i], [at(b, i, 7)]), "bytes": ([a], [len(b)]), "hash": ([a, y], [h])}[name]
        if name in BANGS:
            b = data() if name.startswith("Bang.byte") else word()
            i, a = place(b), v.bytes(b) if name.startswith("Bang.byte") else v.array(b, v.number)
            i = i % 99 if name == "Bang.sum" else i
            return [a] if name == "Bang.last" else [a, i], [BANGS[name](b, i)]
        if name == "sameBytes":
            b = data()
            c = random.choice([b, data(), b[:-1] + b"x", b + b"x"])
            return [v.bytes(b), v.bytes(c)], [b == c]
        if name in ("letters", "length", "isEmpty", "firstByte", "often"):
            s = text(40)
            b, a = s.encode(), v.text(s)
            z = random.choice(b + b"a")
            return {"letters": ([a], [len(s)]), "length": ([a], [len(b)]), "isEmpty": ([a], [not s]), "firstByte": ([a], [at(b, 0, 0)]), "often": ([a, z], [b.count(z)])}[name]
        if name in ("letterAt", "nextPlace", "startsWithA", "readNumber", "isLetterAt"):
            s = random.choice(["", "a", "é", *"0149", "12a"]) + random.choice([text(9), "0815", "42\0"])
            b, a = s.encode(), v.text(s)
            starts = dict(places(s))
            i = random.choice([place(b), random.choice([*starts, 0])])
            c = chr(starts.get(i, ord("A"))) if i < len(b) else ""
            digits_, v_ = "".join(itertools.takewhile(lambda c: c in "0123456789", map(chr, letters_from(s, i)))), y % 2**32
            return {"isLetterAt": ([a, i], [i in starts and i < len(b)]), "letterAt": ([a, i], [ord(c or "?")]), "nextPlace": ([a, i], [i + len(c.encode()) if c else len(b)]), "startsWithA": ([a], [s[:1] == "a"]),
                    "readNumber": ([a, i, v_], [int(str(v_) + digits_) % 2**32])}[name]
        if name in ("same", "differ"):
            s = text(20)
            t = random.choice([s, text(20), s[:-1] + "x", s + "\0"])
            return [v.text(s), v.text(t)], [s == t if name == "same" else 1 + (s == t)]
        if name in ("known", "find"):
            xs, s, i = [text(4) for _ in word(9)], text(4), random.randrange(4)
            if name == "known":
                return [v.array(xs, v.text), v.text(s)], [s in xs]
            return [v.array(xs, v.text), v.text(s), i], [next((j for j in range(i, len(xs)) if xs[j] == s), max(i, len(xs)))]
        sys.exit(f"This script doesn't know {name}.")

    for full, (stacks, code) in codes.items():
        name = full.removeprefix("Rows.")
        for _ in range(300):
            blocks_memory[:] = random.randbytes(SIZE)
            args, (want,) = one(name, Values(blocks_memory))
            if not number(call(full, stacks[0], code, *args), want):
                sys.exit(f"{name} gave a wrong answer.")
            same_memory(name)
    print(f"{len(codes)} functions that look at arrays, bytes and strings ({', '.join(f'{n} {len(c)}' for n, (_, c) in codes.items())} bytes): right 300 times each {on}.")


# A pool of cells, and functions that make values in it. This is what `Pool.lean` and `Counts.lean` say about Lean's own cells, written once more by hand. The desk comes first: the number of the
# first box that nobody has used yet, the number after the last one, and for each size the first free cell. A free cell says in its first eight boxes where the next one is.
DESK = 4096
CONS, BOX = 24, 16
TOP = 3672
# The last place on the desk is a note: how much of the stack the functions may use that somebody handed over.
NOTE = 4088


def fits(n):
    """The first size from `n` on that a block can have."""
    n = max((n + 7) // 8 * 8, 16)
    return n if n < TOP else 1 << max(12, (n - 1).bit_length())


def slot(n):
    """Where on the desk it says which block with `n` boxes is free."""
    return n if n < TOP else TOP + 8 * (n.bit_length() - 1 - 12)


def room_for(k):
    """How many boxes a new array takes that needs room for `k` things."""
    return max(32, 1 << (24 + 8 * k - 1).bit_length())


def text_room(n):
    """How many boxes a string of `n` bytes takes, if it's made out of two others."""
    return max(32, 1 << (32 + n).bit_length())


def literal(text):
    """How many boxes a string takes that's written in the program."""
    return 32 + (len(text.encode()) + 8) // 8 * 8


NUMBER_TEXT = 64


def pushes(n, first=0):
    """What `n` pushes can take, if each of them needs a new block."""
    return sum(room_for(first + i + 1) for i in range(n))


class Cell:
    """One cell of a value: which constructor, how many links it has, and all of its parts. A part is a number, another cell, or bytes."""
    def __init__(self, tag, links, inside=b""):
        self.tag, self.links, self.inside, self.size = tag, links, inside, 8 + 8 * len(links) + len(inside)
        self.forever = False

    def head(self, count):
        """Its first word."""
        return count.to_bytes(4, "little") + self.size.to_bytes(2, "little") + bytes([len(self.links), self.tag])


class Row(Cell):
    """An array: how many things there are and how many there's room for, and then all of them. Its head doesn't say how big it is."""
    def __init__(self, links):
        super().__init__(246, links)
        self.size = fits(24 + 8 * (len(links) + random.choice([0, 0, 1, 2, 7])))
        self.inside = random.randbytes(self.size - 24 - 8 * len(links))

    def head(self, count):
        return count.to_bytes(4, "little") + bytes([0, 0, 0, self.tag]) + len(self.links).to_bytes(8, "little") + ((self.size - 24) // 8).to_bytes(8, "little")


class Text(Cell):
    """A string: how many bytes there are with the 0 at the end, how many there's room for, how many letters that is, and then the bytes."""
    def __init__(self, text):
        super().__init__(249, [])
        data = text.encode() + b"\0"
        self.size = fits(32 + len(data) + random.choice([0, 0, 1, 9, 50]))
        self.inside = len(data).to_bytes(8, "little") + (self.size - 32).to_bytes(8, "little") + len(text).to_bytes(8, "little") + data + random.randbytes(self.size - 32 - len(data))

    def head(self, count):
        return count.to_bytes(4, "little") + bytes([0, 0, 0, self.tag])


BIG = 250
# The first `Nat` that doesn't go in a word.
LIMIT = 2**63


def words_of(n):
    """How many words of 64 bits a number has. 0 has one too."""
    return max(1, (n.bit_length() + 63) // 64)


def number_room(n, words):
    """How many boxes a new number `n` can take, if there may be `words` words in it on the way. A small one goes in a word, and that's no boxes at all."""
    return 0 if n < LIMIT else max(32, 1 << (24 + 8 * words - 1).bit_length())


def sum_room(*xs):
    """The same for adding all of these, one after the other."""
    out, n = 0, xs[0]
    for x in xs[1:]:
        out, n = out + number_room(n + x, max(words_of(n), words_of(x)) + 1), n + x
    return out


class Big(Cell):
    """A number that's too big for a word: how many words there's room for, how many there are, where they are, and then the words, the lowest one first. If it's below 0, how many there are is counted down from 2³²."""
    def __init__(self, n):
        super().__init__(BIG, [])
        self.n, self.below, k = abs(n), n < 0, words_of(abs(n))
        self.size = fits(24 + 8 * (k + random.choice([0, 0, 1, 2, 7])))

    def head(self, count):
        k = words_of(self.n)
        self.inside = (((self.size - 24) // 8).to_bytes(4, "little") + (2**32 - k if self.below else k).to_bytes(4, "little") + (self.at_ + 24).to_bytes(8, "little") + self.n.to_bytes(8 * k, "little")
                       + random.randbytes(self.size - 24 - 8 * k))
        return count.to_bytes(4, "little") + bytes([0, 0, 0, self.tag])


class Box:
    """A reference, and what's in it. Two of these are only the same if they're the same one. `wrote` gets called after each change, if somebody wants to know."""
    wrote = None

    def __init__(self, it):
        self.it = it

    def __setattr__(self, name, value):
        super().__setattr__(name, value)
        if Box.wrote:
            Box.wrote()


class Ref(Cell):
    """The cell of a reference: a link to what's in it. Its head doesn't say that there's a link."""
    def __init__(self, inside):
        super().__init__(253, [inside])

    def head(self, count):
        return count.to_bytes(4, "little") + self.size.to_bytes(2, "little") + bytes([0, self.tag])


def plain(x):
    """What's in there now, also behind the references."""
    return ("ref", plain(x.it)) if isinstance(x, Box) else [plain(y) for y in x] if isinstance(x, list) else tuple(map(plain, x)) if isinstance(x, tuple) else x


# Numbers in a cell that have more than one box each.
WIDE_INSIDE = {"in usize": USIZE, "in float": 8, "in word": 8, "in letter": 4, "in four": 4, "in two": 2}


def is_inside(kind):
    """Is this a number in the cell itself? A kind with others in it, like a list, is a link."""
    return isinstance(kind, str) and kind.startswith("in ")


def places_inside(kinds):
    """Which parts are numbers in the cell itself, in the order that they have in memory, and how many boxes each one has."""
    return [(i, min(8, WIDE_INSIDE.get(kinds[i], 1))) for i in sorted((i for i, k in enumerate(kinds) if is_inside(k)), key=lambda i: -WIDE_INSIDE.get(kinds[i], 1))]


def build(kind, x, known):
    """The cells for `x`. Now and then it takes ones that are there already, so that many can have the same."""
    if kind in ("byte", "answer", "day", "letter", "four", "two", "world") or kind == "nat" and x < LIMIT:
        return bare(x)
    if kind == "int" and -(2**31) <= x < 2**31:
        return bare(x % 2**32)
    if kind == "function":
        # The address of its code, what it remembers, and a `none` that the tests have there.
        return Cell(0, [bare(ADDRESSES[x[0]]), Cell(0, [build(HANDED[x[0]][0], x[1], known), NIL])])
    if kind == "action":
        # The same, for one that works with references. If it remembers something, that's a reference.
        inside = ACTS[x[0]][0]
        return Cell(0, [bare(ADDRESSES[x[0]]), Cell(0, [build(inside, x[1], known), NIL]) if inside else NIL])
    if kind[0] == "ref":
        # That's the one, and not another one with the same in it.
        if id(x) not in known:
            known[id(x)] = Ref(build(kind[1], x.it, known))
        return known[id(x)]
    if kind == "any" and isinstance(x, int):
        return bare(x)
    if kind == "kept":
        # One of Lean's names, levels or expressions, the way `Tests/Exprs.lean` writes it. The number that Lean worked out is what's inside first.
        if "nat" in x:
            return build("nat", x["nat"], known)
        if "text" in x:
            return build("text", x["text"], known)
        if not x["links"] and not x["inside"]:
            return bare(x["tag"])
    key = repr((kind, x))
    if key in known and random.random() < known["often"]:
        return known[key]
    if kind == "kept":
        out = Cell(x["tag"], [build("kept", y, known) for y in x["links"]], bytes(x["inside"]) + random.randbytes(-len(x["inside"]) % 8))
    elif kind == "any":
        out = Cell(x[0], [build("any", y, known) for y in x[1]], bytes(x[2]))
    elif kind in ("nat", "int"):
        out = Big(x)
    elif kind in ("word", "float"):
        out = Cell(0, [], x.to_bytes(8, "little"))
    elif kind == "tree":
        out = NIL if x is None else Cell(1, [build("tree", x[0], known), build("word", x[1], known), build("tree", x[2], known)])
    elif kind[0] == "list":
        out = NIL
        for i in reversed(range(len(x))):
            key = repr((kind, x[i:]))
            if key in known and random.random() < known["often"]:
                out = known[key]
            else:
                out = known[key] = Cell(1, [build(kind[1], x[i], known), out])
        return out
    elif kind[0] == "pair":
        out = Cell(0, [build(k, y, known) for k, y in zip(kind[1:], x)])
    elif kind[0] == "cell":
        # What's "in" the cell is behind the links. The rest of the last eight boxes can be anything.
        inside = b"".join(x[i].to_bytes(n, "little") for i, n in places_inside(kind[1:]))
        out = Cell(0, [build(k, y, known) for k, y in zip(kind[1:], x) if not is_inside(k)], inside + random.randbytes(-len(inside) % 8))
    elif kind[0] == "made":
        kinds = TYPES[kind[1]][x[0]]
        inside = b"".join(x[1 + i].to_bytes(n, "little") for i, n in places_inside(kinds))
        out = Cell(x[0], [build(k, y, known) for k, y in zip(kinds, x[1:], strict=True) if not is_inside(k)], inside + random.randbytes(-len(inside) % 8)) if x[1:] else bare(x[0])
    elif kind[0] == "option":
        out = NIL if x is None else Cell(1, [build(kind[1], x[0], known)])
    elif kind == "text":
        out = Text(x)
    elif kind[0] == "array":
        out = Row([build(kind[1], y, known) for y in x])
    known[key] = out
    return out


# Lean's own types for the algebra behind `grind`: for each constructor, what's in it. A formula like (x + 2)³, a power of a variable, a product of those, and a sum of products with a number each.
FORMULA, POWER, PRODUCT, SUM = [("made", t) for t in ("formula", "power", "product", "sum")]
TYPES = {"formula": [["int"], ["nat"], ["int"], ["nat"], [FORMULA], [FORMULA] * 2, [FORMULA] * 2, [FORMULA] * 2, [FORMULA, "nat"]],
         "power": [["nat", "nat"]], "product": [[], [POWER, PRODUCT]], "sum": [["int"], ["int", PRODUCT, SUM]]}

# One of our own: a number, and in the second constructor many answers too.
RULE = ("made", "rule")
TYPES["rule"] = [["nat"], ["nat", *["in answer"] * 12]]
# Lean's own types for errors: the ones of `IO`, where only a `userError` comes up here, and the ones of `CoreM`, with the place that Lean is at and a message. Then an error of our own, and something that can be one of four things.
IO_ERROR, EXCEPTION, MESSAGE, TEXT_AND_MORE, FORMAT, OOPS, THING = [("made", t) for t in ("io error", "exception", "message", "text and more", "format", "oops", "thing")]
TYPES |= {"io error": [[]] * 18 + [["text"]], "exception": [["any", MESSAGE]], "message": [[TEXT_AND_MORE]], "text and more": [[FORMAT, "any"]], "format": [[]] * 3 + [["text"]],
          "oops": [["nat"], [IO_ERROR]], "thing": [[], ["nat"], [("list", "nat")], []]}
# Lean's own hash maps: how many keys there are, and a row of lists. Each list has a key and a value at a time. A set is a map where every value is `()`.
IN_MAP, IN_SET = ("made", "in map"), ("made", "in set")
TYPES |= {"in map": [[], ["nat", "nat", IN_MAP]], "in set": [[], ["nat", "answer", IN_SET]]}
MAP, SET = [("pair", "nat", ("array", k)) for k in (IN_MAP, IN_SET)]


class Pool:
    """A pool with these values in it, each held as often as it's in `held`, some free cells, and some boxes that nobody has used. Everything is in any order."""
    def __init__(self, memory, held, unused, start=BLOCKS):
        self.memory, self.start, cells, todo = memory, start, {}, [w for w in held if isinstance(w, Cell)]
        while todo:
            c = todo.pop()
            if id(c) not in cells:
                cells[id(c)] = c
                todo += [w for w in c.links if isinstance(w, Cell)]
        counts = collections.Counter(id(w) for w in [*held, *(w for c in cells.values() for w in c.links)] if isinstance(w, Cell))
        free = [random.choice([16, 24, 24, 32, 32, 40, 64, 128]) for _ in range(random.choice([0, 0, 1, 2, 9]))]
        rows = [("cell", c, c.size) for c in cells.values()] + [("free", None, n) for n in free] + [("unused", None, unused)]
        random.shuffle(rows)
        at_, self.tiles = self.start + DESK, []
        memory[:] = random.randbytes(len(memory))
        self.put(self.start, bytes(DESK))
        for what, c, n in rows:
            if random.random() < 0.1:
                at_ += 8
            if at_ + n > self.start + len(memory):
                raise MemoryError
            self.tiles.append((at_, n))
            if what == "cell":
                c.at_ = at_
            elif what == "free":
                self.put(at_, self.word(self.start + slot(n)).to_bytes(8, "little"))
                self.put(self.start + slot(n), at_.to_bytes(8, "little"))
            else:
                self.put(self.start, at_.to_bytes(8, "little") + (at_ + n).to_bytes(8, "little"))
            at_ += n
        # Only now everybody has an address.
        for c in cells.values():
            head = c.head(0 if c.forever else counts[id(c)])
            self.put(c.at_, head + b"".join(self.where(w).to_bytes(8, "little") for w in c.links) + c.inside)
        self.tiles = sorted(t for t in self.tiles if t[1])

    def put(self, at_, data):
        self.memory[at_ - self.start:at_ - self.start + len(data)] = data

    def word(self, at_, n=8):
        return int.from_bytes(self.memory[at_ - self.start:at_ - self.start + n], "little")

    def where(self, w):
        return w.at_ if isinstance(w, Cell) else w

    def left(self):
        return self.word(self.start + 8) - self.word(self.start)

    def read(self, kind, w):
        """Which value this word is."""
        if kind in ("nat", "byte", "answer", "day", "letter", "four", "two"):
            if w % 2 == 1:
                return w // 2
            if kind != "nat" or self.word(w + 7, 1) != BIG:
                sys.exit("A number isn't one any more.")
            n = self.large(w)
            if n < LIMIT:
                sys.exit("A big number says something wrong about itself.")
            return n
        if kind == "int":
            if w % 2 == 0:
                n = self.large(w) if self.word(w + 7, 1) == BIG else 0
                if -(2**31) <= n < 2**31:
                    sys.exit("An `Int` isn't one any more.")
                return n
            if w >= 2**33:
                sys.exit("An `Int` isn't one any more.")
            return (w // 2 + 2**31) % 2**32 - 2**31
        if kind == "word":
            return self.word(w + 8)
        if kind == "float":
            return Bits(self.word(w + 8))
        if kind == "new":
            # Nobody can see which function it is, so here it stays a word. Somebody calls it later.
            return w
        if kind == "function":
            name = next(n for n, a in ADDRESSES.items() if bare(a) == self.word(w + 8))
            return name, self.read(HANDED[name][0], self.word(self.word(w + 16) + 8))
        link = lambda i: self.word(w + 8 + 8 * i)
        if kind == "action":
            name = next(n for n, a in ADDRESSES.items() if bare(a) == link(0))
            return name, self.read(ACTS[name][0], self.word(link(1) + 8)) if ACTS[name][0] else None
        if kind == "tree":
            return None if w == NIL else (self.read("tree", link(0)), self.read("word", link(1)), self.read("tree", link(2)))
        if kind[0] == "list":
            out = []
            while w != NIL:
                out.append(self.read(kind[1], link(0)))
                w = link(1)
            return out
        if kind[0] == "pair":
            return tuple(self.read(k, link(i)) for i, k in enumerate(kind[1:]))
        if kind[0] == "cell":
            links = sum(not is_inside(k) for k in kind[1:])
            at_, inside = w + 8 + 8 * links, {}
            for i, n in places_inside(kind[1:]):
                inside[i], at_ = self.word(at_, n), at_ + n
            i, out = 0, []
            for j, k in enumerate(kind[1:]):
                if is_inside(k):
                    out.append(Bits(inside[j]) if k == "in float" else inside[j])
                else:
                    out, i = out + [self.read(k, link(i))], i + 1
            return tuple(out)
        if kind == "text":
            data = bytes(self.memory[w + 32 - self.start:w + 32 - self.start + self.word(w + 8)])
            text = data[:-1].decode()
            if data[-1] != 0 or self.word(w + 8) > self.word(w + 16) or self.word(w + 24) != len(text):
                sys.exit("A string says something wrong about itself.")
            return text
        if kind[0] == "array":
            return [self.read(kind[1], link(2 + i)) for i in range(link(0))]
        if kind[0] == "made":
            # A type of its own. A constructor with nothing in it is only its number.
            tag = w // 2 if w % 2 == 1 else self.word(w + 7, 1)
            kinds = TYPES[kind[1]][tag]
            links = [k for k in kinds if k != "in answer"]
            inside = iter(self.word(w + 8 + 8 * len(links) + i, 1) for i in range(len(kinds) - len(links)))
            words = iter(map(link, range(len(links))))
            return tag, *(next(inside) if k == "in answer" else self.read(k, next(words)) for k in kinds)
        if kind[0] == "plain":
            # What comes of an `ST` or a `BaseIO`: that's only the answer, so there's no cell around it.
            return self.read(kind[1], w)
        if kind[0] == "ref":
            if self.word(w + 4, 4) != 16 + (253 << 24):
                sys.exit("A reference isn't one any more.")
            return "ref", self.read(kind[1], link(0))
        if kind == "any":
            # Nobody has to know what this is. It only has to be the same one.
            links = self.word(w + 6, 1)
            return w // 2 if w % 2 == 1 else (self.word(w + 7, 1), tuple(self.read("any", link(i)) for i in range(links)), tuple(self.word(w + 8 + 8 * links + i, 1) for i in range(self.word(w + 4, 2) - 8 - 8 * links)))
        if kind[0] in ("out", "except"):
            # What comes of an `EIO`, or an `Except`: an error or an answer. For the first of them, the answer is constructor 0.
            good = (self.word(w + 7, 1) == 0) == (kind[0] == "out")
            return self.read(kind[2], link(0)) if good else ("error", self.read(kind[1], link(0)))
        if kind[0] == "or text":
            return self.read(kind[1], link(0)) if self.word(w + 7, 1) == 1 else ("error", self.read("text", link(0)))
        if kind[0] == "or error":
            # What comes of an `IO`. The errors here are all a `userError`, and that has number 18.
            if self.word(w + 7, 1) == 0:
                return self.read(kind[1], link(0))
            if self.word(link(0) + 7, 1) != 18:
                sys.exit("That's another kind of error.")
            return "error", self.read("text", self.word(link(0) + 8))
        return None if w == NIL else (self.read(kind[1], link(0)),)

    def is_kept(self, w, x):
        """Is this word one of Lean's names, levels or expressions, with the right number in each cell?"""
        if "nat" in x or "text" in x:
            kind, y = next(iter(x.items()))
            return self.read(kind, w) == y
        if not x["links"] and not x["inside"]:
            return w == bare(x["tag"])
        inside = w + 8 + 8 * len(x["links"])
        return w % 2 == 0 and self.word(w + 7, 1) == x["tag"] and self.word(w + 6, 1) == len(x["links"]) and all(self.word(inside + i, 1) == b for i, b in enumerate(x["inside"])) \
            and all(self.is_kept(self.word(w + 8 + 8 * i), y) for i, y in enumerate(x["links"]))

    def large(self, w):
        """The number in this block."""
        k = self.word(w + 12, 4)
        below = k >= 2**31
        k = 2**32 - k if below else k
        n = self.word(w + 24, 8 * k) if k <= self.word(w + 8, 4) else 0
        if self.word(w + 4, 3) != 0 or self.word(w + 16) != w + 24 or n == 0 or words_of(n) != k:
            sys.exit("A big number says something wrong about itself.")
        return -n if below else n

    def right(self, name, held):
        """Every cell says exactly how many have it, and every box is in a cell that somebody has, in a free one, or was never used. So nothing got lost, and nothing is free twice."""
        counts, todo, tiles = collections.Counter(), list(held), []
        while todo:
            w = todo.pop()
            if w % 2 == 0:
                counts[w] += 1
                if counts[w] == 1:
                    size, links, first = self.word(w + 4, 2), self.word(w + 6, 1), 8
                    if self.word(w + 7, 1) == 246:
                        size, links, first = 24 + 8 * self.word(w + 16), self.word(w + 8), 24
                    if self.word(w + 7, 1) == 249:
                        size, links = 32 + self.word(w + 16), 0
                    if self.word(w + 7, 1) == BIG:
                        size, links = 24 + 8 * self.word(w + 8, 4), 0
                    if self.word(w + 7, 1) == 253:
                        links = 1
                    tiles.append((w, size))
                    todo += [self.word(w + first + 8 * i) for i in range(links)]
        for w, n in counts.items():
            if self.word(w, 4) not in (0, n):
                sys.exit(f"After {name}, a cell says that {self.word(w, 4)} have it, and it's {n}.")
        for n in [*range(16, TOP, 8), *(1 << k for k in range(12, 64))]:
            w = self.word(self.start + slot(n))
            while w != 0 and len(tiles) < len(self.memory):
                tiles.append((w, n))
                w = self.word(w)
        tiles += [(self.word(self.start), self.left())] if self.left() else []
        if joined(sorted(tiles)) != joined(self.tiles):
            sys.exit(f"After {name}, some memory got lost, or it's free twice.")


def joined(tiles):
    """The same boxes, with rows that touch as one. If two of them share a box, that's no good."""
    out = []
    for a, n in tiles:
        if out and out[-1][0] + out[-1][1] > a:
            return None
        if out and out[-1][0] + out[-1][1] == a:
            out[-1] = out[-1][0], out[-1][1] + n
        else:
            out.append((a, n))
    return out


def mirror(t):
    return t and (mirror(t[2]), t[1], mirror(t[0]))


def insert(t, x):
    if t is None:
        return None, x, None
    l, y, r = t
    return (insert(l, x), y, r) if x < y else (l, y, insert(r, x)) if x > y else t


def in_order(t):
    return in_order(t[0]) + [t[1]] + in_order(t[2]) if t else []


def flat_room(t):
    """How much room it can take to put the list on the left in front of the one on the right, everywhere in the tree. The one on the left gets turned around twice."""
    return flat_room(t[0]) + flat_room(t[2]) + CONS * (1 + 2 * len(in_order(t[0]))) if t else 0


def way(t, x):
    """How many cells of the tree there are on the way to `x`."""
    return 0 if t is None or t[1] == x else 1 + way(t[0] if x < t[1] else t[2], x)


def adds(xs, k):
    """How much room it can take to add `k` to each of these."""
    return sum(number_room(x + k, max(words_of(x), words_of(k)) + 1) for x in xs)


def downs(n, xs):
    """The same for counting down from `n`, one for each of these at most."""
    return sum(number_room(n - i, words_of(n - i)) for i in range(min(n, len(xs))))


def int_room(i, words=1):
    """How many boxes a new `Int` can take, if there may be `words` words in it on the way."""
    return 0 if -(2**31) <= i < 2**31 else max(32, 1 << (24 + 8 * words - 1).bit_length())


def from_size(i):
    """The same for making it from how far it is from 0."""
    return int_room(i, words_of(-i) if i < 0 else 1)


def size_room(*xs):
    """And for how far these are from 0."""
    return sum(number_room(abs(i), words_of(abs(i))) for i in xs)


def two_small(i, j):
    return all(-(2**31) <= x < 2**31 for x in (i, j))


def gap_room(i, j):
    """Room for |i| - |j|."""
    big = max(abs(i), abs(j))
    return size_room(i, j) + number_room(big, words_of(big)) + from_size(abs(i) - abs(j))


def plus_room(i, j):
    if two_small(i, j):
        return int_room(i + j)
    if (i < 0) != (j < 0):
        return max(gap_room(i, j), gap_room(j, i))
    return size_room(i, j) + adds([abs(i)], abs(j)) + from_size(i + j)


def minus_room(i, j):
    """For i - j. With 0 the two signs are different here."""
    if two_small(i, j):
        return int_room(i - j)
    if (i < 0) == (j < 0):
        return max(gap_room(i, j), gap_room(j, i))
    return size_room(i, j) + adds([abs(i)], abs(j)) + from_size(i - j)


def times_room(i, j):
    return int_room(i * j) if two_small(i, j) else size_room(i, j) + product_room(abs(i), abs(j)) + from_size(i * j)


def turned_room(i):
    return int_room(-i) if two_small(i, 0) else size_room(i) + from_size(-i)


def division_room(i, j):
    """For both `i / j` and `i % j`."""
    up, left = share(i, j)
    if two_small(i, j):
        return int_room(up) + int_room(left)
    a, b = abs(i), abs(j)
    less = number_room(a, words_of(a))
    room = 2 * size_room(i, j) + 2 * share_room(a, b) + from_size(up) + from_size(left)
    return room if i >= 0 else room + 2 * less + adds([(a - 1) // b, (a - 1) % b], 1) + size_room(j) + number_room(b, words_of(b))


LARGE = 123456789012345678901234567890


def product_room(a, b):
    return number_room(a * b, words_of(a) + words_of(b))


def large_room(n):
    """A large number in the program is made from smaller ones."""
    high = n >> 62 << 62
    return product_room(n >> 62, 1 << 62) + adds([high], n - high)


def fibs(n, a, b):
    out = []
    for _ in range(n):
        out, a, b = out + [a], b, a + b
    return out


def steps_from(n, m, x):
    out = [x]
    for _ in range(n):
        out.append(3 * out[-1] % (m + 1))
    return out


def share_room(a, b):
    """The same for `a // b` or `a % b`."""
    return number_room(a, words_of(a) + words_of(b) + 1)


def from_digits(ds, n):
    for d in ds:
        n = n * 10 + d
    return n


def power_room(n, k):
    """The same for nᵏ. Each time around, n turns into n² and k into half of it. From the first odd k on, there's a number to multiply with, too."""
    room, out = 0, None
    while k > 1:
        new = n if out is None else out * n
        room += product_room(n, n) + (product_room(out, n) if k % 2 and out is not None else 0)
        n, k, out = n * n, k // 2, new if k % 2 else out
    return room + (product_room(out, n) if k and out is not None else 0)


def up_room(x, k):
    """The same for `x << k`, which is a power of 2 and a product."""
    return power_room(2, k) + product_room(x, 2**k)


def down_room(x, k):
    """The same for `x >> k`. If k is at least 62, it first finds out if anything's left, with 2⁶², 2¹²⁴, 2²⁴⁸, … up to 2ᵏ."""
    room, j = 0, 62
    while k >= 62:
        if x < 1 << j:
            return room
        if k < 2 * j:
            break
        room, j = room + product_room(1 << j, 1 << j), 2 * j
    return room + power_room(2, k) + share_room(x, 2**k)


def cut_to(x, w):
    """The same for the lowest `w` bits of `x`."""
    return power_room(2, w) + share_room(x, 2**w)


def bits_room(x, y):
    """The same for `x & y`, `x | y` or `x ^ y`."""
    return number_room(max(x, y), max(words_of(x), words_of(y)))


def closest_room(n, extra=3):
    """How much it takes at any one time to get the first digits of `n`, and the 1s behind those. What's done with is free again, for a new number of about that size."""
    return 12 * max(64, number_room(LIMIT, words_of(n) + extra))


def read_room(m, below, e):
    """The same for m · 10ᵉ or m / 10ᵉ."""
    if e > 2048 + below * m.bit_length():
        return closest_room(m)
    return closest_room(m << 4 * e + 64 if below else m * 10**e << 64, words_of(10**e) + 2)


def raised_room(n, k):
    """At least as much as for nᵏ of an `Int`: that, and some copies of n and of the answer. Each of those counts here even if it's small."""
    some = lambda m: 4 * number_room(max(m, LIMIT), words_of(m) + 2)
    return 2 * some(abs(n)) + some(abs(n) ** k) + power_room(abs(n), k)


PIECE = 10**18


def cut_room(n):
    """How much room it can take to cut the last 18 digits off, and to make them text with zeros in front."""
    r = n % PIECE
    zeros = 18 - len(str(r))
    return 2 * share_room(n, PIECE) + literal("") + sum(literal("0") + joins("0" * i, "0") for i in range(zeros)) + NUMBER_TEXT + joins("0" * zeros, str(r))


def number_text(n):
    """How much room a number of any size can take as text."""
    if n < PIECE:
        return NUMBER_TEXT
    room, text = literal(""), ""
    while n >= PIECE:
        room, n, text = room + cut_room(n) + joins(str(n)[-18:], text), n // PIECE, str(n)[-18:] + text
    return room + NUMBER_TEXT + joins(str(n), text)


def common(a, b):
    """Euclid's way, and how many boxes it can take."""
    room = CONS
    while b:
        room, a, b = room + share_room(a, b), b, a % b
    return a, room


def digits(n):
    return [int(d) for d in str(n)]


def factorials(n, k, m):
    out = []
    for _ in range(n):
        out, k, m = out + [m], k + 1, m * k
    return out


def places(text):
    """Where each letter starts, counted in bytes, and which one it is."""
    return list(zip(itertools.accumulate((len(c.encode()) for c in text), initial=0), map(ord, text)))


def letters_from(text, p):
    """What Lean finds if it goes on from here. In the middle of a letter it says that there's an A, and takes one byte."""
    starts, out = dict(places(text)), []
    while p < len(text.encode()):
        c = starts.get(p, ord("A"))
        out, p = out + [c], p + len(chr(c).encode())
    return out


def is_letter(n):
    return n < 0xD800 or 0xDFFF < n < 0x110000


written = lambda cs: "".join(map(chr, cs))
# Lean only does this for the letters from a to z.
loud = lambda s: "".join(c.upper() if "a" <= c <= "z" else c for c in s)
LETTERS = ("list", "letter")
WORDS, NATS, BYTES, ANSWERS = ("list", "word"), ("list", "nat"), ("list", "byte"), ("list", "answer")
ARRAY, WORDS_ARRAY = ("array", "nat"), ("array", "word")
INTS = ("list", "int")
TEXTS = ("list", "text")
DAYS = ["Mon", "Tue", "Wed", "Thu", "Fri", "weekend"]
TASK = ("cell", "in day", "in answer", "text")
JOB = ("pair", "text", WORDS, NATS)
DOT, STROKE = ("cell", "in four", "in four", ("list", "nat")), ("cell", "in letter", "in two", "in answer", "nat", "in four")
READING, READING_SIZE, FLOATS = ("cell", "in float", "nat", "in usize", "in answer", "in word"), 48, ("list", "float")
PLACE = ("cell", "in float", "in float")
SLICE = ("cell", "text", "nat", "nat")
# Settings with many answers in them, and ones with some of each kind.
MANY, MANY_SIZE = ("cell", "nat", NATS, *["in answer"] * 17), 48
SETTINGS, SETTINGS_SIZE = ("cell", "nat", "in day", "in answer", "in answer", "in word", NATS), 40
OF_NINE, OF_NINE_SIZE = ("cell", *["nat"] * 8, "text"), 80
# How much memory an error with a text of a few letters takes: the text, the error around it, and what says that it's one.
FAILS = literal("zero") + 16 + 16
not_zero = lambda x: [x] if x else ("error", "zero")
# For each function: what it gets, what the answer is, how much memory it may ask for, and how much new memory it takes if nobody else has the values. For most
# of them that's none. One that has to remember a lot at once takes a new cell before it lets go of the old one, so it's one ahead the whole time.
NAMED = ("pair", "nat", "text")
LOW_NAMES = ["zero", "one", "two", "many"]


# What Lean says when there's no error to speak of.
NO_ERROR = "(`Inhabited.default` for `IO.Error`)"
ENTRY = ("pair", "text", NATS, "nat")


def at(xs, i, other):
    return xs[i] if i < len(xs) else other


def put(xs, i, x):
    return xs[:i] + [x] + xs[i + 1:]


def insert_var(v, vs):
    """In front of the first one that's larger, if `v` isn't there before that."""
    at = next((k for k, w in enumerate(vs) if v <= w), len(vs))
    return vs if vs[at:at + 1] == [v] else vs[:at] + [v] + vs[at:]


def small_divisors(n):
    """The divisors of `n` from 2 up to its square root."""
    return [x for x in range(2, n + 1) if x * x <= n and n % x == 0]


def number_in(s):
    """The number that a string says, if it says one: digits, and in between them there can be a `_`."""
    return (int(s),) if s.isascii() and re.fullmatch("[0-9]+(_[0-9]+)*", s) else None


def open_counts(xs, k):
    """How the count goes, letter by letter."""
    return list(itertools.accumulate(xs, lambda n, c: n + 1 if c == ord("(") else 0 if c == ord(")") else n + 2, initial=k))


def open_room(xs, k):
    return sum(number_room(n + 2, words_of(n) + 1) for n in open_counts(xs, k))


def weave(n, *xs):
    """One from each list in turn, `n` in all. The first one that has nothing left ends it."""
    out = []
    for _ in range(n):
        first, *xs = xs
        if not first:
            return out + xs[0] + xs[1]
        out, xs = out + first[:1], [*xs, first[1:]]
    return out + xs[0]


def which_list(k, lists):
    """Which list of a hash map has this key? This is how Lean mixes up the hash, and the hash of a number is that number."""
    h = k % 2**64
    h ^= h >> 32
    h ^= h >> 16
    return h & (lists - 1)


def things(chain):
    """All keys with their values in one list of a map."""
    out = []
    while chain[0]:
        out, chain = out + [chain[1:3]], chain[3]
    return out


def chain(xs):
    return functools.reduce(lambda rest, x: (1, *x, rest), reversed(xs), (0,))


def new_map(n):
    """An empty one with room for `n` keys: a list for every three quarters of a key, and then the next power of two."""
    return 0, [(0,)] * (1 << max(n * 4 // 3 - 1, 0).bit_length())


def in_map(m, k):
    return next(((v,) for k_, v in things(m[1][which_list(k, len(m[1]))]) if k_ == k), None)


def put_in(m, k, v, new=True):
    """With `v` for the key `k`. If the key wasn't there, it comes first in its list, and then there can be twice as many lists. With `new` off, a key that's there keeps its value."""
    size, lists = m
    i = which_list(k, len(lists))
    if in_map(m, k):
        return (size, put(lists, i, chain([(k_, v if k_ == k else v_) for k_, v_ in things(lists[i])]))) if new else m
    size, lists = size + 1, put(lists, i, (1, k, v, lists[i]))
    if size * 4 // 3 > len(lists):
        more = [(0,)] * (2 * len(lists))
        for k, v in itertools.chain(*map(things, lists)):
            i = which_list(k, len(more))
            more = put(more, i, (1, k, v, more[i]))
        lists = more
    return size, lists


def drop_from(m, k):
    size, lists = m
    i = which_list(k, len(lists))
    return (size - 1, put(lists, i, chain([x for x in things(lists[i]) if x[0] != k]))) if in_map(m, k) else m


def times_seen(xs):
    return functools.reduce(lambda m, x: put_in(m, x, (in_map(m, x) or (0,))[0] + 1), xs, new_map(8))


def all_new(m, xs, v, first=0, new=True):
    """How much new memory it takes to put all of these in, one after the other, if nobody else has the map. What gets free on the way can only make it less. A copy of all the lists for every key would be far more than this."""
    for x in xs:
        first += put_in_new(m, x, v, new)
        m = put_in(m, x, v, new)
    return first


def pushed(k):
    """How much new memory it takes to push `k` things into an empty array, one after the other. Each time it's full, everything moves into a block that's twice as large. The old one is free then, but it's too small for the next one."""
    return 2 * room_for(k) - 32


def map_room(m, more=0):
    """What it can take to put `more` keys in, one after the other: each time a new cell for the key and one for the map, and maybe a copy of the lists, or twice as many of them."""
    lists, out = len(m[1]), 0
    for size in range(m[0] + 1, m[0] + more + 1):
        out += 64 + room_for(lists)
        if size * 4 // 3 > lists:
            lists *= 2
            out += 2 * room_for(lists) + 32 * size
    return out


def put_in_new(m, k, v, new=True):
    """How much new memory that takes if nobody else has the map. A key that's there gets its new value in the cell that it's in. But to go past another key on the way there, a cell moves before the old one is free, and that's one more.
    A new key takes one cell. Only if there are too few lists for it, a row with twice as many gets pushed together. What's in the old lists moves over in the cells that it's in."""
    lists = m[1]
    if in_map(m, k):
        return 32 if new and things(lists[which_list(k, len(lists))])[0][0] != k else 0
    return 32 + (pushed(2 * len(lists)) if (m[0] + 1) * 4 // 3 > len(lists) else 0)


def mixed_bits(a, b, c, d, e, f, g, x):
    return ((a ^ x) & b | c) ^ (d & (e | (f ^ g)))


def spelled_room(v):
    """Writing out a number with a decimal point, one letter after the other."""
    return literal("") + NUMBER_TEXT * (len(in_words(v)) + 1) + joins("", *in_words(v))


MAKES = {
    # Lean's own hash maps. Everything that's in them has to be in the same place as in Lean's, so the answer is the whole map with its lists.
    "emptyMap": (["nat"], MAP, new_map, lambda n: 24 + 2 * room_for(len(new_map(n)[1])), None),
    "putIn": ([MAP, "nat", "nat"], MAP, put_in, lambda m, k, v: map_room(m, 1) + 32 * (2 * len(things(m[1][which_list(k, len(m[1]))])) + 1), put_in_new),
    "lookIn": ([MAP, "nat"], ("option", "nat"), in_map, lambda m, k: 16, None),
    "isIn": ([MAP, "nat"], "answer", lambda m, k: int(in_map(m, k) is not None), lambda m, k: 0, 0),
    "dropFrom": ([MAP, "nat"], MAP, drop_from, lambda m, k: 24 + room_for(len(m[1])) + 64 * len(things(m[1][which_list(k, len(m[1]))])), lambda m, k: 32 if things(m[1][which_list(k, len(m[1]))]) else 0),
    "listed": ([MAP], ("list", ("pair", "nat", "nat")), lambda m: [*itertools.chain(*map(things, m[1]))], lambda m: 2 * CONS * m[0], None),
    "timesSeen": ([NATS], MAP, times_seen, lambda xs: 56 + 2 * room_for(16) + map_room(new_map(8), len(xs)) + 64 * len(xs), lambda xs: all_new(new_map(8), xs, 1, 24 + pushed(16))),
    "asSet": ([NATS, SET], SET, lambda xs, s: functools.reduce(lambda s, x: put_in(s, x, 0, new=False), xs, s), lambda xs, s: map_room(s, len(xs)), lambda xs, s: all_new(s, xs, 0, new=False)),
    "atPlace": ([ARRAY, "bare word"], "nat", lambda xs, i: xs[i], lambda xs, i: 0, 0),
    "putAt": ([ARRAY, "bare word", "nat"], ARRAY, put, lambda xs, i, x: room_for(len(xs)), 0),
    "keepPlace": (["bare word", NATS], NATS, lambda i, xs: [i] + xs, lambda i, xs: CONS + number_room(i, 1), None),
    "showPlace": (["bare word"], "text", str, lambda i: NUMBER_TEXT, None),
    "keepBoth": (["bare word", "bare word", NATS], NATS, lambda a, b, xs: [a ^ b] + xs, lambda a, b, xs: CONS + number_room(a ^ b, 1), None),
    "halve": ([WORDS], WORDS, lambda xs: [x // 2 for x in xs], lambda xs: (CONS + BOX) * len(xs), 0),
    "half": ([WORDS], WORDS, lambda xs: [x // 2 for x in xs], lambda xs: (CONS + BOX) * len(xs), 0),
    "add": ([NATS, "nat"], NATS, lambda xs, k: [x + k for x in xs], lambda xs, k: CONS * len(xs) + adds(xs, k), adds),
    "join": ([WORDS] * 2, WORDS, lambda xs, ys: xs + ys, lambda xs, ys: CONS * len(xs), 0),
    "backwards": ([WORDS], WORDS, lambda xs: xs[::-1], lambda xs: CONS * len(xs), 0),
    "ifNumber": (["bare word"], WORDS, lambda v: [] if v % 2**63 > 0x7ff << 52 else [v], lambda v: CONS + BOX, None),
    "scaled": (["bare float", FLOATS], FLOATS, lambda k, xs: [its_bits(point(x) * point(k)) for x in xs], lambda k, xs: (CONS + BOX) * (len(xs) + 1), None),
    "meanOf": ([FLOATS], "float", lambda xs: its_bits(over(functools.reduce(lambda a, x: a + point(x), xs, 0.0), float(len(xs)))), lambda xs: BOX * (len(xs) + 2), None),
    "tooLarge": (["bare float", FLOATS], FLOATS, lambda most, xs: [x for x in xs if point(most) < point(x)], lambda most, xs: (CONS + BOX) * (len(xs) + 1), None),
    "spread": (["bare word", "bare float"], ("pair", FLOATS, WORDS), lambda v, x: ([its_bits(float(v)), its_bits(-point(x)), its_bits(abs(point(x))), its_bits(one_of(smaller, True)(point(x), 0.5))], [whole(64)(point(x)), whole(8)(point(x))]),
               lambda v, x: 7 * CONS + 6 * BOX, None),
    "Place.moved": ([PLACE, "bare float", "bare float"], PLACE, lambda p, dx, dy: (its_bits(point(p[0]) + point(dx)), its_bits(point(p[1]) + point(dy))), lambda p, dx, dy: 24, 0),
    "inWords": (["bare float"], "text", lambda x: f"It's {in_words(x)} degrees", lambda x: spelled_room(x) + 2 * literal("It's  degrees") + joins("It's ", in_words(x), " degrees"), None),
    "Place.said": ([PLACE], "text", lambda p: f"({in_words(p[0])}, {in_words(p[1])})", lambda p: sum(map(spelled_room, p)) + 4 * literal(", ") + joins("(", in_words(p[0]), ", ", in_words(p[1]), ")"), None),
    "eachDown": ([FLOATS], FLOATS, lambda xs: [its_bits(rounded_to(math.floor)(point(x))) for x in xs], lambda xs: (CONS + BOX) * (len(xs) + 1), None),
    "weighed": (["bare word", "bare word", "bare float"], FLOATS, lambda n, k, x: [its_bits(float(n * k % 2**64) * point(x))], lambda n, k, x: CONS + BOX, None),
    "asFloats": ([NATS], FLOATS, lambda ns: [its_bits(closest(n)) for n in ns], lambda ns: (CONS + BOX) * (len(ns) + 1) + sum(map(closest_room, ns)), None),
    "belowToo": ([INTS], FLOATS, lambda ns: [its_bits(closest(n)) for n in ns], lambda ns: (CONS + BOX) * (len(ns) + 1) + sum(closest_room(abs(n)) for n in ns), None),
    "average": ([NATS], "float", lambda ns: its_bits(over(closest(sum(ns)), float(len(ns)))), lambda ns: BOX * 2 + closest_room(sum(ns)) + sum(adds([a], n) for a, n in zip(itertools.accumulate([0, *ns]), ns)), None),
    "readAs": (["nat", "bare answer", "nat"], "float", lambda m, below, e: its_bits(read_as(m, below, e)), lambda m, below, e: read_room(m, below, e), None),
    "wordLengths": ([TEXTS], FLOATS, lambda ss: [its_bits(float(len(x))) for x in ss], lambda ss: (CONS + BOX) * (len(ss) + 1), None),
    "lowWords": ([NATS], WORDS, lambda ns: [x % 2**64 for x in ns], lambda ns: (CONS + BOX) * (len(ns) + 1), None),
    "sizeInBits": (["nat"], "nat", lambda n: n.bit_length(), lambda n: closest_room(n), None),
    "above": ([WORDS, "bare word"], WORDS, lambda xs, k: [x for x in xs if x > k], lambda xs, k: CONS * len(xs), 0),
    "zip": ([NATS] * 2, ("list", ("pair", "nat", "nat")), lambda xs, ys: list(zip(xs, ys)), lambda xs, ys: (CONS + CONS) * min(len(xs), len(ys)), 0),
    "merge": ([WORDS] * 2, WORDS, None, lambda xs, ys: CONS * (len(xs) + len(ys)), 0),
    "low": ([BYTES, "bare byte"], BYTES, lambda xs, k: [1 if x > k else (x + 2) % 256 for x in xs], lambda xs, k: CONS * len(xs), CONS),
    "flips": ([ANSWERS], ANSWERS, lambda xs: [1 - x for x in xs], lambda xs: CONS * len(xs), 0),
    "cap": ([WORDS, "bare word"], WORDS, lambda xs, k: [min(x, k) for x in xs], lambda xs, k: (CONS + BOX) * len(xs), 0),
    "less": ([NATS, "nat"], NATS, lambda xs, k: [max(x - k, 0) for x in xs], lambda xs, k: CONS * len(xs) + sum(number_room(x, words_of(x)) for x in xs), lambda xs, k: sum(number_room(x, words_of(x)) for x in xs)),
    "copies": (["nat", "nat"], NATS, lambda n, x: [x] * n, lambda n, x: CONS * n, None),
    "pair": (["bare byte", "bare byte"], ("list", "byte"), lambda x, b: [x, (x + 1) % 256] if b else [], lambda x, b: 2 * CONS, None),
    "far": ([WORDS], WORDS, lambda xs: [(x + 1) % 2**64 for x in xs], lambda xs: (CONS + BOX) * len(xs), 0),
    "twoOf": (["bare word"], WORDS, lambda x: [x, x], lambda x: 2 * (CONS + BOX), None),
    "between": (["bare word", WORDS], ("list", WORDS), lambda x, xs: [[x, x], xs, [(x + 1) % 2**64] * 2], lambda x, xs: 4 * (CONS + BOX) + 3 * CONS, None),
    "threeOf": ([NATS], ("list", NATS), lambda xs: [[x] * 3 for x in xs], lambda xs: 4 * CONS * len(xs), None),
    "fourMore": (["nat"], NATS, lambda x: [x] * 4, lambda x: 4 * CONS, None),
    "fourOf": ([NATS], ("list", NATS), lambda xs: [[x] * 4 for x in xs], lambda xs: 5 * CONS * len(xs), None),
    "head": ([NATS], ("option", "nat"), lambda xs: (xs[0],) if xs else None, lambda xs: 16, None),
    "tryAdd": (["bare word"] * 2, ("option", "word"), lambda x, y: (x + y,) if x + y < 2**64 else None, lambda x, y: 16 + BOX, None),
    "firstOnes": ([NATS, "nat"], NATS, lambda xs, n: xs[:n], lambda xs, n: CONS * len(xs) + downs(n, xs), lambda xs, n: downs(n, xs)),
    "swap": ([("pair", NATS, NATS)], ("pair", NATS, NATS), lambda p: (p[1], p[0]), lambda p: CONS, 0),
    "insert": (["tree", "bare word"], "tree", insert, lambda t, x: (way(t, x) + 1) * 32 + BOX, None),
    "mirror": (["tree"], "tree", mirror, lambda t: 32 * len(in_order(t)), 0),
    "build": ([WORDS, "tree"], "tree", lambda xs, t: functools.reduce(insert, xs, t), lambda xs, t: (32 * (len(xs) + len(in_order(t)) + 1) + BOX) * len(xs), None),
    "flattened": (["tree"], WORDS, in_order, flat_room, None),
    "raised": (["int", "nat"], "int", lambda n, k: n**k, raised_room, None),
    "toList": (["tree", WORDS], WORDS, lambda t, xs: in_order(t) + xs, lambda t, xs: CONS * len(in_order(t)), None),
    # Numbers of any size. Each new one that doesn't go in a word gets a block.
    "workOut": (["nat"] * 2, NATS, lambda a, b: [a + b, max(a - b, 0), a * b], lambda a, b: adds([a], b) + number_room(a, words_of(a)) + product_room(a, b) + 3 * CONS, None),
    "ask": (["bare byte", "nat", "nat"], ANSWERS, lambda k, a, b: [int([a < b, a <= b, a > b, a == b, a != b, a < b + 1 and a != b][min(k, 5)])], lambda k, a, b: CONS + (adds([b], 1) if k >= 5 else 0), None),
    "askSmall": (["bare byte", "nat"], ANSWERS, lambda k, a: [int([a < 1000, a <= 1000, a > 1000, a == 1000, a != 1000, a < 1000 or a == 2000][min(k, 5)])], lambda k, a: CONS, None),
    "inOrder": (["nat"] * 2, NATS, lambda a, b: [min(a, b), max(a, b)], lambda a, b: 2 * CONS, None),
    "fibs": (["nat"] * 3, NATS, lambda n, a, b: fibs(n, a, b), lambda n, a, b: CONS * n + sum(adds([x], y) for x, y in itertools.pairwise(fibs(n + 1, a, b))), None),
    "factorials": (["nat"] * 3, NATS, lambda n, k, m: factorials(n, k, m), lambda n, k, m: CONS * n + sum(adds([k + i], 1) + product_room(x, k + i) for i, x in enumerate(factorials(n, k, m))), None),
    "fromWord": (["bare word"], NATS, lambda x: [x, x + 1, x * x], lambda x: 4 * number_room(x, 1) + adds([x], 1) + product_room(x, x) + 3 * CONS, None),
    "plusLarge": (["nat"], NATS, lambda n: [n + LARGE, 2**64], lambda n: large_room(LARGE) + adds([n], LARGE) + large_room(2**64) + 2 * CONS, None),
    # Numbers that can be below 0, of any size too.
    "intWork": (["int"] * 2, INTS, lambda i, j: [i + j, i - j, i * j, -i], lambda i, j: 4 * CONS + plus_room(i, j) + minus_room(i, j) + times_room(i, j) + turned_room(i), None),
    "intShare": (["int"] * 2, INTS, lambda i, j: [*share(i, j)] if j else [], lambda i, j: 2 * CONS + division_room(i, j) if j else 0, None),
    "intAsk": (["bare byte", "int", "int"], ANSWERS, lambda k, i, j: [int([i < j, i <= j, i > j, i == j, i != j, i < -3 or j >= 1000][min(k, 5)])], lambda k, i, j: CONS, None),
    "intSum": ([INTS], "int", sum, lambda xs: sum(plus_room(a, x) for a, x in zip(itertools.accumulate([0, *xs]), xs)), None),
    "intInsert": (["int", INTS], INTS, lambda i, xs: (lambda k: xs[:k] + [i] + xs[k:])(next((k for k, j in enumerate(xs) if i <= j), len(xs))), lambda i, xs: CONS * (len(xs) + 1), None),
    "sizes": ([INTS], NATS, lambda xs: [abs(x) for x in xs], lambda xs: CONS * len(xs) + size_room(*xs), 0),
    "signs": ([INTS], ANSWERS, lambda xs: [int(x < 0) for x in xs], lambda xs: CONS * len(xs), 0),
    "difference": (["nat"] * 2, "int", lambda a, b: a - b, lambda a, b: from_size(a) + from_size(b) + minus_room(a, b), None),
    "farAway": (["int"], INTS, lambda i: [i + LARGE, i * -(2**64), 2**31 - 1, -(2**31)],
                lambda i: 4 * CONS + large_room(LARGE) + from_size(LARGE) + plus_room(i, LARGE) + large_room(2**64) + from_size(2**64) + turned_room(2**64) + times_room(i, -(2**64)) + int_room(2**31), None),
    # The pair still has `y` while `-y` is made, so that's a new block, even if nobody else has the pair.
    "Place.turn": ([("pair", "int", "int")], ("pair", "int", "int"), lambda p: (-p[1], p[0]), lambda p: CONS + turned_room(p[1]), lambda p: int_room(-p[1], words_of(abs(p[1])))),
    "upBy": ([("array", "int"), "int"], ("array", "int"), lambda xs, k: [x + k for x in xs], lambda xs, k: room_for(0) + pushes(len(xs)) + sum(plus_room(x, k) for x in xs), None),
    # One number in a structure is just that number, and a proof that comes along isn't there.
    "further": ([NATS], NATS, lambda xs: [x + 1 for x in xs], lambda xs: CONS * len(xs) + adds(xs, 1), None),
    "atStart": (["text"], ("pair", "text", "nat"), lambda s: (s, 0), lambda s: CONS, None),
    "atEnd": (["text"], ("pair", "text", "nat"), lambda s: (s, len(s.encode())), lambda s: CONS, None),
    "firstList": ([("array", ("pair", NATS, "nat"))], NATS, lambda ps: ps[0][0] if ps else [], lambda ps: 0, 0),
    "Shelf.put": ([("pair", ("array", ARRAY), "nat"), "nat"], ("pair", ("array", ARRAY), "nat"), lambda s, x: (s[0] + [[x]], x),
                  lambda s, x: room_for(len(s[0]) + 1) + room_for(0) + pushes(1) + CONS, None),
    # So far it copies the array, also if nobody else has it.
    "turnFront": ([ARRAY], ARRAY, lambda xs: [xs[1], xs[0], xs[2]], lambda xs: room_for(3), None),
    # Ways to do something. One with a single thing in it is that thing, and one that only says what's true is the word for constructor 0.
    "startWith": (["nat"], NATS, lambda n: [n, n], lambda n: 2 * CONS, None),
    "inFrontOfIt": (["nat", NATS], NATS, lambda x, i: [x] + i, lambda x, i: CONS, None),
    "nones": (["nat"], ARRAY, lambda n: [0] * n, lambda n: room_for(0) + pushes(n), None),
    "through": ([NATS], NATS, lambda xs: xs, lambda xs: 0, 0),
    "stillToCome": ([NATS], NATS, lambda xs: xs, lambda xs: 0, 0),
    "farBelow": (["nat"], "answer", lambda k: 0, lambda k: 0, 0),
    "onward": ([NATS], "answer", lambda xs: 0, lambda xs: 0, 0),
    "bySize": (["nat"], "answer", lambda n: 0, lambda n: 0, 0),
    # A piece of a text is the text and two places in it. The proofs that go with them aren't there.
    "wholeText": (["text"], SLICE, lambda s: (s, 0, len(s.encode())), lambda s: 32, None),
    "atItsEnd": ([SLICE], ("pair", "nat", "nat"), lambda s: (s[2] - s[1],) * 2, lambda s: CONS, None),
    "upToThere": ([SLICE, "nat", "nat"], ("pair", "nat", "nat"), lambda s, a, b: (min(a, b), b), lambda s, a, b: CONS, None),
    "fromThere": ([SLICE, "nat"], ("option", SLICE), lambda s, p: ((s[0], s[1] + p, s[2]),) if p else None, lambda s, p: 32 + 16, None),
    "stretch?": ([NATS, "nat", "nat"], ("option", ("pair", "nat", "nat")), lambda xs, a, b: ((a, b),) if a <= b else None, lambda xs, a, b: CONS + 16, None),
    "other?": ([NATS, "nat", "nat"], ("option", "nat"), lambda xs, a, b: (a,) if a != b else None, lambda xs, a, b: 16, None),
    "EvenOdd.count": ([("pair", "nat", "nat"), "letter"], ("pair", "nat", "nat"), lambda n, d: (n[0] + (d % 2 == 0), n[1] + d % 2), lambda n, d: CONS + adds([n[d % 2]], 1), None),
    # Loops over ranges, lists and the letters of a string, the way that Lean's own library writes them. What goes into a list is in an array first.
    "firstTo": (["nat"], NATS, lambda n: list(range(1, n + 1)), lambda n: room_for(0) + pushes(n) + CONS * n, None),
    "threes": (["nat"], NATS, lambda n: list(range(3, n + 1, 3)), lambda n: room_for(0) + pushes(n // 3) + CONS * (n // 3), None),
    "smallDivisors": (["nat"], NATS, lambda n: small_divisors(n), lambda n: room_for(0) + pushes(n) + CONS * n, None),
    "addAll": ([ARRAY], "nat", sum, lambda xs: 24 * (len(xs) + 1) + sum_room(0, *xs), None),
    "fewOf": ([NATS, "nat"], NATS, lambda xs, n: xs[:n], lambda xs, n: room_for(0) + pushes(len(xs)) + (CONS * 4 + 32) * (len(xs) + 1), None),
    "restOf": ([NATS, "nat"], NATS, lambda xs, n: xs[n:], lambda xs, n: room_for(0) + pushes(len(xs)) + (CONS * 4 + 32) * (len(xs) + 1), None),
    "fromLarge": ([NATS, "nat"], NATS, lambda xs, n: list(itertools.dropwhile(lambda x: x < n, xs)), lambda xs, n: room_for(0) + pushes(len(xs)) + (CONS * 4 + 32) * (len(xs) + 1), None),
    "paired": ([NATS] * 2, ("list", ("pair", "nat", "nat")), lambda xs, ys: list(zip(xs, ys)), lambda xs, ys: room_for(0) + pushes(len(xs)) + (CONS * 8 + 64) * (len(xs) + len(ys) + 1), None),
    "noDivisors": (["nat"], "answer", lambda n: int(n >= 2 and not small_divisors(n)), lambda n: 256, None),
    "anyThree": ([NATS], "answer", lambda xs: int(3 in xs), lambda xs: (CONS + 32) * (len(xs) + 1), None),
    "partSum": ([ARRAY], "nat", lambda xs: sum(xs[1:]), lambda xs: sum_room(0, *xs), None),
    "weighted": ([ARRAY], "nat", lambda xs: sum(i * x for i, x in enumerate(xs)), lambda xs: 256 + sum_room(0, *(i * x for i, x in enumerate(xs))) * 4, None),
    "countA": (["text"], "nat", lambda s: s.count("a"), lambda s: 32, None),
    "untilSpace": (["text"], LETTERS, lambda s: [ord(c) for c in s.split(" ")[0]][::-1], lambda s: CONS * len(s), None),
    "anyDigit": (["text"], "answer", lambda s: int(any(c in "0123456789" for c in s)), lambda s: 0, None),
    "onlyA": (["text"], "answer", lambda s: int(set(s) <= {"a"}), lambda s: 0, None),
    "hasSpace": (["text"], "answer", lambda s: int(" " in s), lambda s: 0, None),
    "pieces": (["text"], TEXTS, lambda s: s.split(" "), lambda s: room_for(0) + pushes(s.count(" ") + 1) + sum(32 + 2 * CONS + literal("") + NUMBER_TEXT * len(t) + joins("", *t) for t in s.split(" ")), None),
    "number?": (["text"], ("option", "nat"), number_in, lambda s: 256 + 64 * len(s), None),
    # Strings joined from pieces, changed letter by letter and read from the end, and loops up to half an array's size.
    "countedUp": (["nat"], "text", lambda n: " ".join(map(str, range(n + 1))), lambda n: 256 + sum(4 * NUMBER_TEXT + literal(" ") + 2 * text_room(len(str(n)) * (i + 1) + i + 1) for i in range(n + 1)), None),
    "wordsIn": (["text"], ("array", "text"), lambda s: [w for w in s.replace(",", " ").split(" ") if w], lambda s: 256 + pushes(len(s) + 1) + sum(64 + literal("") + joins("", *w) for w in s.replace(",", " ").split(" ")), None),
    "accented": (["text"], "text", lambda s: s.replace("e", "é"), lambda s: literal("") + joins("", *s.replace("e", "é")) + 32 * len(s), None),
    "thatStartWith": ([TEXTS, "text"], TEXTS, lambda ws, s: [w for w in ws if w.startswith(s)], lambda ws, s: CONS * 2 * len(ws), None),
    "turnedAround": (["text"], "text", lambda s: s[::-1], lambda s: literal("") + room_for(0) + pushes(len(s)) + joins("", *s[::-1]) + 32 * len(s), None),
    "sameBothWays": ([ARRAY], "answer", lambda xs: int(xs == xs[::-1]), lambda xs: (CONS + 16) * (len(xs) // 2 + 1), None),
    "placesAlike": ([ARRAY], NATS, lambda xs: [i for i in range(len(xs) // 2) if xs[i] == xs[-1 - i]][::-1], lambda xs: CONS * len(xs), None),
    # Where the compiler once went round in a circle.
    "stepsFrom": (["nat"] * 3, "nat", lambda n, m, x: steps_from(n, m, x)[-1], lambda n, m, x: sum(product_room(3, x) + adds([m], 1) + share_room(3 * x, m + 1) for x in steps_from(n, m, x)[:-1]), None),
    "cubed": (["int"], "int", lambda a: a**3, lambda a: raised_room(a, 3), None),
    "orZero": ([ARRAY], ARRAY, lambda xs: xs or [0], lambda xs: room_for(0) + pushes(1), None),
    "firstItem": ([ARRAY], ("option", "nat"), lambda xs: (xs[0],) if xs else None, lambda xs: 16, None),
    "sizeIfOther": ([ARRAY] * 2, ("option", "nat"), lambda xs, ys: None if xs == ys else (len(xs),), lambda xs, ys: 16, None),
    # Types that are only a choice between names, and structures with a `Bool` in them.
    "Day.name": (["bare day"], "text", lambda d: DAYS[min(d, 5)], lambda d: literal(DAYS[min(d, 5)]), None),
    "freeDays": ([("list", "day")], ("list", "day"), lambda ds: [d for d in ds if d >= 5], lambda ds: CONS * len(ds), 0),
    "orFriday": (["bare day", "bare answer"], ("list", "day"), lambda d, free: [d] if free else [d, 4], lambda d, free: 2 * CONS, None),
    "newTask": (["bare day", "text"], TASK, lambda d, s: (d, 0, s), lambda d, s: 24, None),
    "Task.turn": ([TASK], TASK, lambda t: (t[0], 1 - t[1], t[2]), lambda t: 24, 0),
    "Task.late": ([TASK, "bare day"], ("option", "text"), lambda t, d: None if t[1] or t[0] != d else (t[2],), lambda t, d: 16, None),
    "Mark.day": ([("pair", "day", "answer")], ("list", "day"), lambda m: [m[0]], lambda m: CONS, 0),
    # The letters of a string, each one as its number. Python counts letters, and Lean counts bytes.
    "lettersFrom": (["text", "nat"], LETTERS, lambda s, p: letters_from(s, p), lambda s, p: CONS * len(letters_from(s, p)), None),
    "putLetters": ([LETTERS, "text"], "text", lambda cs, s: s + written(cs), lambda cs, s: NUMBER_TEXT * len(cs) + joins(s, *written(cs)), None),
    "asText": ([LETTERS], "text", written, lambda cs: literal("") + NUMBER_TEXT * len(cs) + joins("", *written(cs)), None),
    "widths": ([LETTERS], NATS, lambda cs: [len(chr(c).encode()) for c in cs], lambda cs: CONS * len(cs), 0),
    "louder": ([LETTERS, "text"], "text", lambda cs, s: s + loud(written(cs)), lambda cs, s: NUMBER_TEXT * len(cs) + joins(s, *loud(written(cs))), None),
    "codes": ([LETTERS], NATS, lambda cs: cs, lambda cs: CONS * len(cs), 0),
    "fromCodes": ([NATS], LETTERS, lambda ns: [n if is_letter(n) else ord("?") for n in ns], lambda ns: CONS * len(ns), 0),
    "digitsIn": ([LETTERS], LETTERS, lambda cs: [c for c in cs if 48 <= c < 58], lambda cs: CONS * len(cs), 0),
    "quoted": (["bare letter"], "text", lambda c: f"'{chr(c)}'", lambda c: NUMBER_TEXT + 2 * literal("'") + joins("'", chr(c), "'"), None),
    "firsts": ([TEXTS], LETTERS, lambda ss: [ord(s[0]) for s in ss if s], lambda ss: CONS * len(ss), 0),
    "letterThere": (["text", "nat"], ("option", "letter"), lambda s, n: next(((c,) for i, c in places(s) if i == n), None), lambda s, n: 16, None),
    # A place can be any number, also one that doesn't fit in a register.
    "letterOrA": (["text", "nat"], ("option", "letter"), lambda s, n: next(((c,) for i, c in places(s) if i == n), (ord("A"),)), lambda s, n: 16, None),
    "placeAfter": (["text", "nat"], NATS, lambda s, n: [n + next((len(chr(c).encode()) for i, c in places(s) if i == n), 1)],
                   lambda s, n: CONS + (0 if n < len(s.encode()) else adds([n], 1)), None),
    "otherIds": ([NATS, "nat"], NATS, lambda xs, i: [x for x in xs if x != i], lambda xs, i: CONS * len(xs), 0),
    # Functions that ask for a proof, and ones that call those and ask the question first.
    "backFrom": ([ARRAY, "nat"], NATS, lambda xs, i: xs[:i][::-1], lambda xs, i: CONS * i, None),
    "backFromAny": ([ARRAY, "nat"], NATS, lambda xs, i: xs[:i][::-1] if i <= len(xs) else [], lambda xs, i: CONS * i if i <= len(xs) else 0, None),
    "addUp": ([NATS] * 2, NATS, lambda xs, ys: [x + y for x, y in zip(xs, ys)], lambda xs, ys: sum(CONS + sum_room(x, y) for x, y in zip(xs, ys)), lambda xs, ys: sum(sum_room(x, y) for x, y in zip(xs, ys))),
    "sums": ([NATS] * 2, NATS, lambda xs, ys: [x + y for x, y in zip(xs, ys)] if len(xs) == len(ys) else [],
             lambda xs, ys: sum(CONS + sum_room(x, y) for x, y in zip(xs, ys)) if len(xs) == len(ys) else 0, None),
    "headAgain": ([NATS], NATS, lambda xs: xs[:1] + xs, lambda xs: CONS, None),
    "headTwice": ([NATS], NATS, lambda xs: xs[:1] + xs, lambda xs: 2 * CONS, None),
    "alone": ([("option", "text")], TEXTS, lambda o: [*o], lambda o: CONS, None),
    "asList": ([("option", "text")], TEXTS, lambda o: [*o] if o else [], lambda o: CONS, None),
    "smallName": (["nat"], "text", lambda n: LOW_NAMES[n], lambda n: literal(LOW_NAMES[n]), None),
    "nameOf": (["nat"], "text", lambda n: LOW_NAMES[min(n, 3)], lambda n: literal(LOW_NAMES[min(n, 3)]), None),
    "trade": ([ARRAY, "nat", "nat", "nat"], ARRAY, lambda xs, i, j, x: put(exchange(xs, i, j), i, x), lambda xs, i, j, x: 2 * room_for(len(xs)), 0),
    "tradeAny": ([ARRAY, "nat", "nat", "nat"], ARRAY, lambda xs, i, j, x: put(exchange(xs, i, j), i, x) if i < len(xs) and j < len(xs) else xs, lambda xs, i, j, x: 2 * room_for(len(xs)), 0),
    "itemAt": ([TEXTS, "nat"], TEXTS, lambda xs, i: [xs[i]], lambda xs, i: CONS, None),
    "itemAtAny": ([TEXTS, "nat"], TEXTS, lambda xs, i: xs[i:i + 1], lambda xs, i: CONS, None),
    "Part.both": ([("pair", "nat", "nat"), ARRAY], NATS, lambda p, xs: [xs[p[0]], xs[p[1]]], lambda p, xs: 2 * CONS, None),
    "ends": ([ARRAY, "nat", "nat"], NATS, lambda xs, i, j: [xs[i], xs[j]] if i < j < len(xs) else [], lambda xs, i, j: 3 * CONS, None),
    "samePair": ([("pair", "word", "text")] * 2, "answer", lambda p, q: int(p == q), lambda p, q: 0, None),
    "oneIfOther": ([("option", "nat")] * 2 + [NATS], NATS, lambda a, b, xs: xs if a == b else [1] + xs, lambda a, b, xs: CONS, None),
    "dropSame": ([NAMED, ("list", NAMED)], ("list", NAMED), lambda p, ps: [q for q in ps if q != p], lambda p, ps: CONS * len(ps), 0),
    "oneIfEqual": ([NATS] * 3, NATS, lambda a, b, xs: [1] + xs if a == b else xs, lambda a, b, xs: CONS, None),
    "oneIfSame": ([NATS] * 3, NATS, lambda a, b, xs: [1] + xs if a == b else xs, lambda a, b, xs: CONS, None),
    "insertVar": (["nat", NATS], NATS, insert_var, lambda v, vs: CONS * (len(vs) + 1), None),
    "laterOf": (["nat"] * 2, NATS, lambda p, q: [max(p, q)], lambda p, q: CONS, None),
    "oneUp": ([("list", "four")], ("list", "four"), lambda xs: [(x + 1) % 2**32 for x in xs], lambda xs: CONS * len(xs), 0),
    "smallOnes": ([("list", "two"), "bare two"], ("list", "two"), lambda xs, k: [x for x in xs if x < k], lambda xs, k: CONS * len(xs), 0),
    "signsIn": ([LETTERS], BYTES, lambda cs: [{"+": 1, "-": 2, "∀": 3}.get(chr(c), 0) for c in cs], lambda cs: CONS * len(cs), 0),
    "startsWith": ([LETTERS], ("option", "nat"), lambda cs: (16,) if written(cs[:2]) == "0x" else (8,) if written(cs[:1]) == "0" else None, lambda cs: 16, None),
    "monthOf": (["text"], ("option", "nat"), lambda s: {"jan": (1,), "feb": (2,), "märz": (3,)}.get(s), lambda s: 16 + literal("jan") + literal("feb") + literal("märz"), None),
    "lastDigit": (["nat"], ("option", "nat"), lambda n: (n % 10,), lambda n: 16 + share_room(n, 10), None),
    "shared": (["nat"] * 2, NATS, lambda a, b: [a // b, a % b] if b else [0, a], lambda a, b: 2 * share_room(a, b) + 2 * CONS, None),
    "commonest": (["nat"] * 2, NATS, lambda a, b: [math.gcd(a, b)], lambda a, b: common(a, b)[1], None),
    "digitsOf": (["nat", NATS], NATS, lambda n, ds: digits(n) + ds, lambda n, ds: CONS * len(str(n)) + sum(2 * share_room(n // 10**i, 10) for i in range(len(str(n)) - 1)), None),
    "power": (["nat"] * 2, NATS, lambda n, k: [n**k], lambda n, k: power_room(n, k) + CONS, None),
    "shifted": (["nat"] * 2, NATS, lambda n, k: [n << k, n >> k], lambda n, k: up_room(n, k) + down_room(n, k) + 2 * CONS, None),
    "farDown": (["nat"] * 2, NATS, lambda n, k: [n >> k] if n >> k & 1 else [], lambda n, k: down_room(n, k) + share_room(n >> k, 2) + (down_room(n, k) + CONS if n >> k & 1 else 0), None),
    "bitsOfBoth": (["nat"] * 2, NATS, lambda n, m: [n & m, n | m, n ^ m], lambda n, m: 3 * number_room(max(n, m), max(words_of(n), words_of(m))) + 3 * CONS, None),
    "lowest": (["nat"], ("option", "word"), lambda n: (n % 2**64,), lambda n: BOX + 16, None),
    "nearPowers": (["nat"], NATS, lambda n: [2**64 + n, n % 2**32, n >> 70],
                   lambda n: large_room(2**64) + sum_room(2**64, n) + share_room(n, 2**32) + large_room(2**70) + share_room(n, 2**70) + 3 * CONS, None),
    # These answer with a number.
    "sumOf": ([NATS], "nat", sum, lambda xs: sum_room(0, *xs[::-1]), None),
    "productOf": ([NATS, "nat"], "nat", lambda xs, p: p * math.prod(xs), lambda xs, p: sum(product_room(p * math.prod(xs[:i]), x) for i, x in enumerate(xs)), None),
    "largestOf": ([ARRAY], "nat", lambda xs: max([0, *xs]), lambda xs: 0, None),
    "fromDigits": ([NATS, "nat"], "nat", lambda ds, n: from_digits(ds, n), lambda ds, n: sum(product_room(m := from_digits(ds[:i], n), 10) + sum_room(m * 10, d) for i, d in enumerate(ds)), None),
    "lengths": ([NATS] * 2, "nat", lambda xs, ys: len(xs) + len(ys), lambda xs, ys: 0, None),
    "factorialIn": (["nat"], NATS, lambda n: [math.factorial(n)], lambda n: sum(product_room(i + 1, math.factorial(i)) for i in range(n)) + CONS, None),
    # These go through a pool, because a number may not fit in a register or because there's a value to clean up. The last two can do both.
    "isBig": (["nat"] * 2, "answer", lambda n, m: int(n * m > 1000), product_room, None),
    "factorialBy": (["nat"] * 2, "nat", lambda n, p: math.factorial(n) * p, lambda n, p: sum(adds([i], 1) + product_room(p * math.perm(n, n - i - 1), i + 1) for i in range(n)), None),
    "manyWays": (["nat"], "answer", lambda n: int(math.factorial(n) > 10**20), lambda n: sum(adds([i], 1) + product_room(math.perm(n, n - i - 1), i + 1) for i in range(n)) + power_room(10, 20) + large_room(10**20), None),
    "isThere": (["nat", NATS], "answer", lambda x, xs: int(x in xs), lambda x, xs: 0, None),
    "howOften": ([WORDS, "bare word"], "word", lambda xs, x: xs.count(x), lambda xs, x: BOX * (len(xs) + 1), None),
    "twice.any": (["nat"], "nat", lambda n: 2 * n, lambda n: adds([n], n), None),
    "commonOf.any": (["nat"] * 2, "nat", math.gcd, lambda a, b: common(a, b)[1], None),
    # Arrays. A push takes no new memory if there's room for one more, and otherwise a block that's twice as big, so there the script works out for itself what's fine.
    "oneMore": ([ARRAY, "nat"], ARRAY, lambda xs, x: xs + [x], lambda xs, x: room_for(len(xs) + 1), None),
    "oneLess": ([WORDS_ARRAY], WORDS_ARRAY, lambda xs: xs[:-1], lambda xs: room_for(len(xs)), 0),
    "three": (["bare word"] * 2, WORDS_ARRAY, lambda x, y: [x, y, x], lambda x, y: room_for(0) + pushes(3) + 3 * BOX, None),
    "setAt": ([ARRAY, "nat", "nat"], ARRAY, lambda xs, i, x: xs[:i] + [x] + xs[i + 1:] if i < len(xs) else xs, lambda xs, i, x: room_for(len(xs)), 0),
    "exchange": ([WORDS_ARRAY, "nat", "nat"], WORDS_ARRAY, lambda xs, i, j: exchange(xs, i, j), lambda xs, i, j: room_for(len(xs)), 0),
    "lookUp": ([ARRAY, "nat"], ("option", "nat"), lambda xs, i: (xs[i],) if i < len(xs) else None, lambda xs, i: 16, None),
    "lastOne": ([ARRAY], ("option", "nat"), lambda xs: (xs[-1],) if xs else None, lambda xs: 16, None),
    "halves": ([WORDS_ARRAY], WORDS_ARRAY, lambda xs: [x // 2 for x in xs], lambda xs: room_for(0) + pushes(len(xs)) + BOX * len(xs), None),
    "numbered": ([ARRAY, "nat"], ("array", ("pair", "nat", "nat")), lambda xs, k: [(x, k + i) for i, x in enumerate(xs)],
                 lambda xs, k: room_for(0) + pushes(len(xs)) + CONS * len(xs) + sum(sum_room(k, i) for i in range(len(xs))), None),
    "byPlace": ([ARRAY], ARRAY, lambda xs: [i + x for i, x in enumerate(xs)], lambda xs: room_for(0) + pushes(len(xs)) + sum(sum_room(i, x) for i, x in enumerate(xs)), None),
    "behind": ([ARRAY] * 2, ARRAY, lambda xs, ys: xs + ys, lambda xs, ys: pushes(len(ys), len(xs)), None),
    "turned": ([ARRAY], ARRAY, lambda xs: xs[::-1], lambda xs: room_for(len(xs)) * (len(xs) // 2), 0),
    "big": ([ARRAY, "nat"], ARRAY, lambda xs, k: [x for x in xs if x > k], lambda xs, k: room_for(0) + pushes(len(xs)), None),
    "countTo": (["nat"], ARRAY, lambda n: list(range(n)), lambda n: room_for(0) + pushes(n), None),
    "toArray": ([WORDS], WORDS_ARRAY, lambda xs: xs, lambda xs: room_for(0) + pushes(len(xs)), None),
    "fromArray": ([ARRAY], NATS, lambda xs: xs, lambda xs: CONS * len(xs), None),
    "withSum": ([ARRAY], ARRAY, lambda xs: xs + [sum(xs)], lambda xs: room_for(len(xs) + 1) + sum_room(0, *xs), None),
    "before": ([ARRAY, "nat"], ARRAY, lambda xs, x: xs[:xs.index(x)] if x in xs else xs, lambda xs, x: room_for(0) + pushes(len(xs)), None),
    "whereIs": ([ARRAY, "nat"], ("option", "nat"), lambda xs, x: (xs.index(x),) if x in xs else None, lambda xs, x: CONS * (len(xs) + 1) + 40, None),
    "evens": (["nat"], NATS, lambda n: list(range(0, n, 2))[::-1], lambda n: CONS * len(range(0, n, 2)), None),
    "evensInRow": (["nat"], ARRAY, lambda n: list(range(0, n, 2)), lambda n: room_for(0) + pushes(len(range(0, n, 2))), None),
    # Each turn can need three large numbers: where it is, how far it is to the end, and the one in the array.
    "inSteps": (["nat", "nat", "nat"], ARRAY, lambda a, n, s: list(range(a, n, s)), lambda a, n, s: room_for(0) + pushes(len(range(a, n, s))) + (len(range(a, n, s)) + 1) * 3 * number_room(a + n + s, words_of(a + n + s) + 1), None),
    "eachThird": ([ARRAY], ARRAY, lambda xs: xs[::3], lambda xs: room_for(0) + pushes(len(xs[::3])), None),
    "eachSoMany": ([ARRAY, "nat"], ARRAY, lambda xs, s: list(itertools.takewhile(bool, xs[::s])), lambda xs, s: room_for(0) + pushes(len(xs[::s])), None),
    "doubles": (["nat"], ARRAY, lambda n: [2 * i for i in range(n)], lambda n: room_for(0) + pushes(n), None),
    "after": ([ARRAY, "nat"], ARRAY, lambda xs, i: xs[i:], lambda xs, i: room_for(0) + pushes(max(len(xs) - i, 0)), None),
    "bump": ([ARRAY, "nat"], ARRAY, lambda xs, i: xs[:i] + [x + 1 for x in xs[i:]], lambda xs, i: room_for(len(xs)) * max(len(xs) - i, 0) + adds(xs[i:], 1), lambda xs, i: adds(xs[i:], 1)),
    "sort": ([ARRAY], ARRAY, sorted, lambda xs: room_for(len(xs)) * sum(x > y for i, x in enumerate(xs) for y in xs[i + 1:]), 0),
    "inRow": ([("array", ARRAY), "nat", "nat"], ("array", ARRAY), lambda t, i, x: t[:i] + [t[i] + [x]] + t[i + 1:] if i < len(t) else t,
              lambda t, i, x: room_for(len(t)) + max([room_for(len(r) + 1) for r in t], default=0), None),
    # Something may be missing here, and then it's what Lean has as the default. `check_defaults` compares this with what Lean's own code says.
    "Bang.at_": ([ARRAY, "nat"], ARRAY, lambda xs, i: [at(xs, i, 0)], lambda xs, i: room_for(0) + pushes(1), None),
    "Bang.name": ([("array", "text"), "nat"], "text", lambda xs, i: "Happy " + at(xs, i, ""), lambda xs, i: literal("Happy ") + literal("") + joins("Happy ", at(xs, i, "")), None),
    "Bang.last": ([("array", "text")], "text", lambda xs: xs[-1] if xs else "", lambda xs: literal(""), None),
    "Bang.head": ([TEXTS], "text", lambda xs: at(xs, 0, ""), lambda xs: literal(""), None),
    "Bang.rest": ([NATS], NATS, lambda xs: xs[1:], lambda xs: 0, 0),
    "Bang.nth": ([NATS, "nat"], "nat", lambda xs, i: at(xs, i, 0), lambda xs, i: (len(xs) + 1) * number_room(i, words_of(i)), None),
    "Bang.inside": ([("option", NATS)], NATS, lambda x: x[0] if x else [], lambda x: 0, 0),
    "Bang.cell": ([("array", ARRAY), "nat", "nat"], "nat", lambda t, i, j: at(at(t, i, []), j, 0), lambda t, i, j: room_for(0), None),
    "Bang.set": ([ARRAY, "nat", "nat"], ARRAY, lambda xs, i, x: put(xs, i, x) if i < len(xs) else xs, lambda xs, i, x: room_for(len(xs)), 0),
    "Bang.never": (["nat"], NATS, lambda n: at([[1], [2, 2]], n, []), lambda n: 2 * CONS, None),
    "Bang.says": (["nat"], "text", lambda n: "fine" if n else "", lambda n: literal("fine"), None),
    "Bang.entry": ([("array", ENTRY), "nat"], ENTRY, lambda xs, i: at(xs, i, ("", [], 0)), lambda xs, i: literal("") + 32, None),
    "Bang.grade": ([("list", ("pair", "nat", "text"))], ("pair", "nat", "text"), lambda xs: at(xs, 0, (6, "none")), lambda xs: literal("none") + CONS, None),
    "Bang.orFail": ([ARRAY, "nat"], ("or error", "nat"), lambda xs, i: ("error", NO_ERROR) if i == 5 else at(xs, i, 0), lambda xs, i: literal(NO_ERROR) + 16 + 16, None),
    "Pile.put": ([("pair", ARRAY, "nat"), "nat"], ("pair", ARRAY, "nat"), lambda p, x: (p[0] + [x], p[1] + 1), lambda p, x: room_for(len(p[0]) + 1) + CONS + adds([p[1]], 1), None),
    # Strings. A literal and the text of a number get blocks of their own, and `++` makes room for more if there isn't enough.
    "greeting": (["bare word"], "text", lambda _: "hi, é ∀ 🎉", lambda _: literal("hi, é ∀ 🎉"), None),
    "nothing": (["bare word"], "text", lambda _: "", lambda _: literal(""), None),
    "together": (["text"] * 2, "text", lambda s, t: s + t, lambda s, t: joins(s, t), None),
    "repeated": (["text"], "text", lambda s: s + s, lambda s: joins(s, s), None),
    "shout": (["text"], "text", lambda s: s + "!", lambda s: literal("!") + joins(s, "!"), None),
    "endLine": (["text"], "text", lambda s: s + "\n", lambda s: literal("\n") + joins(s, "\n"), None),
    "numberText": (["nat"], "text", str, number_text, None),
    "wordText": (["bare word"], "text", lambda n: str(n // 4), lambda n: NUMBER_TEXT, None),
    "hello": (["text"], "text", lambda s: f"Hello, {s}!", lambda s: literal("Hello, ") + literal("!") + joins("Hello, ", s, "!"), None),
    "answer": (["text", "nat"], "text", lambda s, n: f"{s} = {n}\n", lambda s, n: literal(" = ") + number_text(n) + literal("\n") + joins(s, " = ", str(n), "\n"), None),
    "orNobody": (["text"], "text", lambda s: s or "nobody", lambda s: literal("") + literal("nobody"), None),
    "longer": (["text"] * 2, "text", lambda s, t: t if len(s) < len(t) else s, lambda s, t: 0, 0),
    "sameOr": (["text"] * 2, "text", lambda s, t: s if s == t else f"{s}/{t}", lambda s, t: literal("/") + joins(s, "/", t), None),
    "lines": ([TEXTS], "text", lambda xs: "".join(x + "\n" for x in xs), lambda xs: literal("") + sum(literal("\n") + joins(x, "\n", "".join(y + "\n" for y in xs[i + 1:])) for i, x in enumerate(xs)), None),
    "joined": ([("array", "text")], "text", "".join, lambda xs: literal("") + joins("", *xs), None),
    "commas": ([NATS], "text", lambda xs: "".join(f"{x}, " for x in xs) + ".", lambda xs: literal(".") + sum(number_text(x) + literal(", ") + joins(str(x), ", ", "".join(f"{y}, " for y in xs[i + 1:]) + ".") for i, x in enumerate(xs)), None),
    "stars": (["nat"], "text", lambda n: "*" * n, lambda n: literal("") + n * literal("*") + joins("", *"*" * n), None),
    "withName": ([("array", "text"), "text"], ("array", "text"), lambda xs, s: xs + [s + "."], lambda xs, s: literal(".") + joins(s, ".") + room_for(len(xs) + 1), None),
    "without": ([TEXTS, "text"], TEXTS, lambda xs, s: [x for x in xs if x != s], lambda xs, s: CONS * len(xs), 0),
    # Functions in `IO`. The answer comes in a small cell of its own, and so does an error.
    "notZero": (["bare word"], ("or error", WORDS), not_zero, lambda x: 56 if x else FAILS, None),
    "bothOf": (["bare word"] * 2, ("or error", ("list", WORDS)), lambda x, y: [[x], [y]] if x and y else ("error", "zero"), lambda x, y: 56 + 56 + 64 if x and y else 56 * (x > 0) + FAILS + 16, None),
    "orJustZero": ([WORDS], ("or error", WORDS), lambda xs: xs or [0], lambda xs: 32 if xs else 128, None),
    "halvesOf": ([WORDS], ("or error", WORDS), lambda xs: [x // 2 for x in xs] if all(xs) else ("error", "zero"), lambda xs: 16 + 56 * len(xs) if all(xs) else FAILS, None),
    "firstOf": ([NATS], ("or error", "nat"), lambda xs: xs[0] if xs else ("error", "none"), lambda xs: 16 if xs else FAILS, None),
    "needSome": ([NATS], ("or error", "nat"), lambda xs: 0 if xs else ("error", "none"), lambda xs: 16 if xs else FAILS, None),
    "withMore": ([NATS] * 2, ("or error", NATS), lambda xs, more: xs + more if more else ("error", "none"), lambda xs, more: 2 * CONS * len(xs) + 16 if more else FAILS, None),
    "keepAll": ([NATS] * 2, ("or error", ("pair", "nat", NATS)), lambda xs, before: (5, xs + before), lambda xs, before: 2 * CONS * len(xs) + 88, None),
    "outside": ([NATS], NATS, lambda xs: [1] + xs, lambda xs: CONS, None),
    "allNotZero": ([WORDS], ("or error", WORDS_ARRAY), lambda xs: xs if all(xs) else ("error", "zero"), lambda xs: room_for(0) + pushes(len(xs)) + FAILS, None),
    "beforeZero": ([WORDS], WORDS, lambda xs: xs[:xs.index(0) if 0 in xs else None][::-1], lambda xs: 64 + 2 * CONS * len(xs), None),
    "arrayNotZero": ([ARRAY], ("or error", "nat"), lambda xs: ([0] + xs)[-1] if all(xs) else ("error", "zero"), lambda xs: 16 if all(xs) else FAILS, None),
    # A `match` that takes more than one look at a constructor.
    "kindOf": ([INTS], "nat", lambda xs: 0 if not xs else 1 if xs[0] == 0 else 2 if xs[0] == -1 else 3 if xs[:2] == [5, -7] else 0, lambda xs: 0, 0),
    "placeOf": ([("array", "letter"), "nat"], ("option", "nat"), lambda xs, i: (0 if xs[i] == ord("z") else i,) if i < len(xs) else None, lambda xs, i: 16, None),
    "openCount": ([("array", "letter"), "nat"], "nat", lambda xs, k: open_counts(xs, k)[-1], lambda xs, k: open_room(xs, k), None),
    "upToTwo": ([ARRAY], "nat", lambda xs: sum(xs) if len(xs) < 3 else 9, lambda xs: sum_room(*xs) if len(xs) == 2 else 0, None),
    "threeLess": ([("option", "nat")], "nat", lambda o: 7 if o is None else o[0] - 3 if o[0] > 2 else o[0] + 10, lambda o: downs(o[0], range(3)) if o else 0, None),
    "takenApart": ([INTS], "nat", lambda xs: max(abs(xs[0]) - 1, 0) if xs else 0, lambda xs: 2 * number_room(abs(xs[0]), words_of(xs[0])) if xs else 0, None),
    "unlessZero": (["int"], ("option", "int"), lambda i: (i,) if i else None, lambda i: 16, None),
    "aboveThree": (["nat"], "nat", lambda n: n - 4, lambda n: downs(n, range(4)), None),
    "firstTwo": ([NATS], "nat", lambda xs: xs[min(len(xs), 2) - 1] if xs else 7, lambda xs: 0, 0),
    "frontOf": ([NATS], "nat", lambda xs: xs[0], lambda xs: 0, 0),
    "fullOf": (["nat", ("array", "letter")], ("array", "letter"), lambda n, xs: xs + [ord("a")] * n, lambda n, xs: pushes(n, len(xs)), None),
    "threeAnd": (["nat"], NATS, lambda k: [3, k], lambda k: room_for(0) + pushes(3) + 2 * CONS, None),
    "noZ": ([("array", "letter")], NATS, lambda xs: [sum(x != ord("z") for x in xs)], lambda xs: CONS + (len(xs) + 1) * 2 * CONS, None),
    # Numbers whose width is an argument. In memory each one is a plain number, and it's below 2ʷ.
    "wideSum": (["nat"] * 3, "nat", lambda w, x, y: (x + y) % 2**w, lambda w, x, y: sum_room(x, y) + cut_to(x + y, w), None),
    "wideMinus": (["nat"] * 3, "nat", lambda w, x, y: (x - y) % 2**w, lambda w, x, y: power_room(2, w) + number_room(2**w, words_of(2**w)) + sum_room(2**w - y, x) + cut_to(2**w - y + x, w), None),
    "wideTimes": (["nat"] * 3, "nat", lambda w, x, y: x * y % 2**w, lambda w, x, y: product_room(x, y) + cut_to(x * y, w), None),
    "wideUp": (["nat"] * 3, "nat", lambda w, x, k: (x << k) % 2**w, lambda w, x, k: up_room(x, k) + cut_to(x << k, w), None),
    "wideNot": (["nat"] * 2, "nat", lambda w, x: 2**w - 1 - x, lambda w, x: power_room(2, w) + number_room(2**w, words_of(2**w)) + bits_room(2**w - 1, x), None),
    "sideBySide": (["nat"] * 4, "nat", lambda v, w, x, y: x << w | y, lambda v, w, x, y: up_room(x, w) + bits_room(x << w, y), None),
    "cutOut": (["nat"] * 4, "nat", lambda w, x, hi, lo: (x >> lo) % 2**(max(hi - lo, 0) + 1), lambda w, x, hi, lo: down_room(x, lo) + cut_to(x >> lo, max(hi - lo, 0) + 1), None),
    "turnedBits": (["nat"] * 3, "nat", lambda w, x, k: (x << k) % 2**w | x >> max(w - k, 0),
                   lambda w, x, k: up_room(x, k) + cut_to(x << k, w) + down_room(x, max(w - k, 0)) + bits_room((x << k) % 2**w, x >> max(w - k, 0)), None),
    "ones": (["nat"] * 2, "nat", lambda w, x: x.bit_count(), lambda w, x: sum(down_room(x, i) + share_room(x >> i, 2) for i in range(w)) + cut_to(x.bit_count(), w), None),
    "topBit.any": (["nat"] * 2, "answer", lambda w, x: x >> w - 1 if w else 0, lambda w, x: down_room(x, w - 1) + share_room(x >> w - 1, 2) if w else 0, None),
    "sameBits": (["nat"] * 3, "answer", lambda w, x, y: int(x == y), lambda w, x, y: 0, None),
    "lessBits": (["nat"] * 3, "answer", lambda w, x, y: int(x < y), lambda w, x, y: 0, None),
    "clockTimes": (["nat"] * 3, "nat", lambda n, a, b: a * b % n, lambda n, a, b: product_room(a, b) + share_room(a * b, n), None),
    "clockBack": (["nat"] * 3, "nat", lambda n, a, b: (a - b) % n, lambda n, a, b: number_room(n, words_of(n)) + sum_room(n - b, a) + share_room(n - b + a, n), None),
    "onClock": (["nat"] * 2, "nat", lambda n, k: k % (n + 1), lambda n, k: adds([n], 1) + share_room(k, n + 1), None),
    # Values that nobody can describe. The functions never look inside, so here they're something that's easy to compare.
    "joinFloats": ([WORDS] * 2, WORDS, lambda xs, ys: xs + ys, lambda xs, ys: CONS * len(xs), 0),
    "pick": (["bare answer", WORDS, WORDS], ("option", WORDS), lambda first, a, b: (a if first else b,), lambda first, a, b: 16, None),
    "Job.add": ([JOB, "nat"], JOB, lambda j, n: (j[0], j[1], [n] + j[2]), lambda j, n: CONS + 32, None),
    "Job.title": ([JOB], "text", lambda j: j[0], lambda j: 0, 0),
    # Numbers that Lean puts in a cell in a way of its own.
    "Reading.next": ([READING], READING, lambda r: (r[0], r[1] + 1, *r[2:]), lambda r: READING_SIZE + adds([r[1]], 1), lambda r: adds([r[1]], 1)),
    "Reading.moved": ([READING, "bare word"], READING, lambda r, p: (*r[:2], p, 1, r[4]), lambda r, p: READING_SIZE, 0),
    "Reading.weighed": ([READING, "bare float"], READING, lambda r, x: (x, *r[1:]), lambda r, x: READING_SIZE, 0),
    "Reading.apart": ([READING], ("pair", FLOATS, WORDS), lambda r: ([r[0], 0x3FE0000000000000], [r[2], 7]), lambda r: 5 * CONS + 4 * BOX, None),
    "reading": ([FLOATS, "bare word"], ("option", READING), lambda xs, p: ((xs[0], 0, p, 0, usual(xs[0])),) if xs else None, lambda xs, p: READING_SIZE + 16, None),
    "noReading": ([NATS], ("pair", READING, NATS), lambda ns: ((0, 0, 0, 0, 0), ns), lambda ns: READING_SIZE + CONS, None),
    "places": ([("list", READING)], WORDS, lambda rs: [r[2] for r in rs], lambda rs: (CONS + BOX) * len(rs), None),
    "lastPlace": ([WORDS, "bare word"], "word", lambda xs, y: xs[-1] if xs else y, lambda xs, y: BOX * (len(xs) + 1), None),
    "lastValue": ([FLOATS, "bare float"], "float", lambda xs, y: xs[-1] if xs else y, lambda xs, y: BOX * (len(xs) + 1), None),
    # Numbers of two and four boxes, and letters.
    "Dot.both": ([DOT], ("list", "four"), lambda p: [p[0], p[1]], lambda p: 2 * CONS, None),
    "corner": (["bare four"], DOT, lambda x: (x, x, []), lambda x: 24, None),
    "Dot.turned": ([DOT], DOT, lambda p: (p[1], p[0], p[2]), lambda p: 24, 0),
    "stroke": (["bare letter", "bare two", "bare four"], STROKE, lambda c, n, color: (c, n, int(c == ord("A")), 0, color), lambda *_: 32, None),
    "Stroke.again": ([STROKE], STROKE, lambda s: (s[0], (s[1] + 1) % 2**16, s[2], s[3] + 1, s[4]), lambda s: 32 + adds([s[3]], 1), lambda s: adds([s[3]], 1)),
    "Stroke.as": ([STROKE, "bare letter"], STROKE, lambda s, c: (c, *s[1:]), lambda s, c: 32, 0),
    "Stroke.beside": ([STROKE, "bare four"], ("list", STROKE), lambda s, color: [s, (*s[:4], color)], lambda s, color: 32 + 2 * CONS, None),
    "Stroke.apart": ([STROKE], ("pair", "letter", ("pair", "two", "four")), lambda s: (s[0], (s[1], s[4])), lambda s: 2 * CONS, None),
    "letters": ([("list", STROKE)], ("list", "letter"), lambda ss: [s[0] for s in ss], lambda ss: CONS * len(ss), None),
    "noStroke": ([NATS], ("pair", STROKE, NATS), lambda ns: ((65, 0, 0, 0, 0), ns), lambda ns: 32 + CONS, None),
    "nameOr": ([("option", "text"), WORDS, NATS], ("or error", "text"), lambda s, *_: s[0] if s else "nobody", lambda s, *_: literal("nobody") + 16, None),
    "bothMaps": ([WORDS], WORDS, lambda xs: [x // 2 + 1 for x in xs], lambda xs: 2 * (CONS + BOX) * len(xs), 0),
    # With more numbers than there are registers for them.
    "eightNumbers": (["nat"] * 8, NATS, lambda a, b, c, d, e, f, g, h: [h, a + b, c, d * e, f, g], lambda a, b, c, d, e, f, g, h: 6 * CONS + sum_room(a, b) + product_room(d, e), None),
    "joinSeven": (["text"] * 7, "text", lambda *xs: xs[-1] + "".join(xs[:-1]), lambda *xs: joins(xs[-1], *xs[:-1]), None),
    "weave": (["nat"] + [NATS] * 7, NATS, weave, lambda n, *xs: CONS * (n + max(map(len, xs))), None),
    "keepsMany": (["bare word"] * 7 + [WORDS], WORDS, lambda *k: [mixed_bits(*k[:7], x) for x in k[7]], lambda *k: (CONS + BOX) * len(k[7]), 0),
    "Big.turn": ([OF_NINE], OF_NINE, lambda x: (*x[1:8], x[0], x[8]), lambda x: OF_NINE_SIZE, 0),
    "nineIn": (["nat"] * 8 + ["text"], OF_NINE, lambda a, b, *xs: (b, a, *xs), lambda *xs: OF_NINE_SIZE, None),
    # These five aren't from the namespace `Tests.Making`.
    "refund": (["nat", "nat"], ("option", "nat"), lambda paid, price: (paid - price,) if price <= paid else None, lambda paid, price: 16 + number_room(paid, words_of(paid)), None),
    "Values.noMark": ([WORDS], "answer", lambda xs: int(not xs), lambda xs: 0, 0), "forget": ([BYTES], BYTES, lambda xs: [], lambda xs: 0, 0), "leaveIt": ([BYTES], BYTES, lambda xs: xs, lambda xs: 0, 0),
    "next": ([BYTES], BYTES, lambda xs: [(x + 1) % 256 for x in xs], lambda xs: CONS * len(xs), 0),
    "names": (["nat"], TEXTS, lambda n: [str(n), "and", str(n // 2)], lambda n: number_text(n) + number_text(n // 2) + share_room(n, 2) + literal("and") + 3 * CONS, None)}


NOT_IN_MAKING = {"refund", "Values.noMark", "forget", "leaveIt", "next"}


# Copies of settings. With somebody else around, the whole cell is new.
MAKES |= {
    "Settings.deeper": ([MANY], MANY, lambda s: (s[0] + 1, *s[1:]), lambda s: MANY_SIZE + adds([s[0]], 1), lambda s: adds([s[0]], 1)),
    "Settings.noNames": ([MANY], MANY, lambda s: (s[0], [], *s[2:]), lambda s: MANY_SIZE, 0),
    "Settings.turned": ([MANY], MANY, lambda s: (*s[:2], s[18], *s[3:10], 1 - s[10], *s[11:18], s[2]), lambda s: MANY_SIZE, 0),
    "Settings.which": ([MANY], NATS, lambda s: s[1] if s[2] else [] if s[18] else [s[0]], lambda s: CONS, None),
    "Settings.ask": ([SETTINGS], SETTINGS, lambda s: (*s[:2], 1 - s[2], s[2], *s[4:]), lambda s: SETTINGS_SIZE, 0),
    "Settings.withKey": ([SETTINGS, "bare word", "answer"], SETTINGS, lambda s, k, a: (*s[:2], a, s[3], k, s[5]), lambda s, k, a: SETTINGS_SIZE, 0),
    "Settings.inMode": ([SETTINGS, "bare day"], SETTINGS, lambda s, m: (s[0], m, *s[2:]), lambda s, m: SETTINGS_SIZE, 0),
    "Settings.switchOff": ([SETTINGS], SETTINGS, lambda s: (s[0], 0, *s[2:]), lambda s: SETTINGS_SIZE, 0),
    "Settings.swapped": ([("cell", "in answer", "in answer")], ("cell", "in answer", "in answer"), lambda b: b[::-1], lambda b: 16, 0),
    "Settings.later": ([RULE], RULE, lambda r: (r[0], r[1] + r[0], *r[2:]), lambda r: 32 + adds([r[1]], 1), lambda r: adds([r[1]], 1) if r[0] else 0),
    "Settings.fresh": (["answer", "bare answer", NATS], SETTINGS, lambda a, b, ns: (1, 7 - 1, a, b, 7, ns), lambda a, b, ns: SETTINGS_SIZE, None),
    "Settings.answers": ([SETTINGS], ANSWERS, lambda s: [s[2], s[3], s[2] & s[3]], lambda s: 3 * CONS, None)}
NOT_IN_MAKING |= {n for n in MAKES if n.startswith("Settings.")}


# Functions to hand over: what each one remembers, what it does, and how much new memory a call can take. While a test runs, `ADDRESSES` says where the code of each one is.
HANDED = {
    "inFront": ("word", lambda x, xs: [x] + xs, lambda x, xs: CONS),
    "behind": (WORDS, lambda ys, xs: xs + ys, lambda ys, xs: CONS * len(xs)),
    "capped": ("nat", lambda k, x: (x,) if x < k else None, lambda k, x: 16),
    "fallback": (NATS, lambda ys, o: ([o[0]] if o else []) + ys, lambda ys, o: CONS)}
ADDRESSES = {}
# Which of them `apply` was asked for.
CALLED = collections.Counter()


def apply(f, x):
    CALLED[f[0]] += 1
    return HANDED[f[0]][1](f[1], x)


applying = lambda f, x: HANDED[f[0]][2](f[1], x)
LISTS, MAYBE, NAT = ("inFront", "behind"), ("capped",), ("fallback",)


def times(f, n, xs, count=False):
    """`f` as often as `n` says, or how much memory that can take."""
    took = 0
    for _ in range(n):
        took, xs = took + applying(f, xs), apply(f, xs)
    return took if count else xs


# What gets one of those: which functions fit for each argument that is one, and then the same as in `MAKES`.
HANDS = {
    "twice": ([LISTS, WORDS], WORDS, lambda f, xs: times(f, 2, xs), lambda f, xs: times(f, 2, xs, True)),
    "times": ([LISTS, "nat", WORDS], WORDS, times, lambda f, n, xs: times(f, n, xs, True)),
    "andThen": ([MAYBE, NAT, "nat"], NATS, lambda f, g, x: apply(g, apply(f, x)), lambda f, g, x: applying(f, x) + applying(g, apply(f, x))),
    "either": (["bare byte", MAYBE, MAYBE, "nat"], ("option", "nat"), lambda b, f, g, x: apply(f if b else g, x), lambda *_: 16),
    "chosen": (["bare byte", MAYBE, MAYBE, "nat"], ("option", "nat"), lambda b, f, g, x: apply(f if b else g, x), lambda *_: 16),
    "callEach": ([("list", MAYBE), "nat"], ("list", ("option", "nat")), lambda fs, x: [apply(f, x) for f in fs], lambda fs, x: sum(applying(f, x) + CONS for f in fs)),
    "firstFrom": ([NAT], "nat", lambda f: (apply(f, None) or [0])[0], lambda f: applying(f, None)),
    "leavesNone": ([LISTS, WORDS], "answer", lambda f, xs: int(not apply(f, xs)), applying),
    "keepTwo": ([MAYBE], ("list", "function"), lambda f: [f, f], lambda f: 2 * CONS),
    "table": ([MAYBE, "nat"], ("list", ("option", "nat")), lambda f, n: [apply(f, i) for i in range(n)][::-1], lambda f, n: sum(applying(f, i) + CONS for i in range(n))),
    "oneEach": ([NATS, MAYBE], ("list", "function"), lambda xs, f: [f for _ in xs], lambda xs, f: CONS * len(xs)),
    "orThisOne": ([("option", "function"), LISTS], ("option", "function"), lambda o, f: o or (f,), lambda *_: 16)}


def joins(first, *more):
    """What it can take to put all of these behind the first one, one after the other, if each time there's a new block."""
    out, n = 0, len(first.encode())
    for text in more:
        n += len(text.encode())
        out += text_room(n)
    return out


def exchange(xs, i, j):
    if i < len(xs) and j < len(xs):
        xs = xs[:]
        xs[i], xs[j] = xs[j], xs[i]
    return xs


def both(xs, ys, b):
    zs = xs + ys
    return [([x // 2 for x in zs], zs), (zs, zs), None] if b else [None]


# The ones that may catch an error: what they get, what the answer is, everything that can come out, and how much memory they may ask for. If there's enough, the first one comes out. `None` is the error.


def next_prime(n):
    p = n + 1
    while any(p % d == 0 for d in range(2, math.isqrt(p) + 1)):
        p += 1
    return p


def shrink(n, xs):
    while n > 10:
        for x in xs:
            n //= x + 1
        n = max(n - 1, 0)
    return n


def all_below(limit, xs):
    out = []
    for x in xs:
        while x > limit:
            x //= 2
        out.append(x)
    return out


def path(n, seen):
    while n > 1:
        n, seen = n // 2 if n % 2 == 0 else 3 * n + 1, [n] + seen
    return seen


def count_down(n):
    count = 0
    while n > 10:
        if n == 13:
            return "error", f"thirteen after {count}"
        n, count = n - 3, count + 1
    return count


def halve(n, a):
    while a > n:
        a //= 2
    return 0, a


def halvings(n):
    """How much room it takes at most to halve this again and again."""
    return n.bit_length() * (number_room(n, words_of(n)) + 16)


def out_of_both(n):
    s = 0
    for i in range(n, 0, -1):
        for j in range(i, 0, -1):
            if j == 9:
                return s
            s += 1
    return s


def out_of_three(n):
    s = 0
    for i in range(n, 0, -1):
        for j in range(i, 0, -1):
            if j == 7:
                break
            k = j
            while k > 1:
                if k == 9:
                    return s
                k, s = k // 2, s + 1
    return s


def until_inside(n):
    i = n | 1
    while True:
        j = i
        while j > 3:
            if j == 7:
                return i
            j //= 2
        i += j


# Functions that nobody proved to end. Each of these calls does.
MAKES |= {
    "Ending.stepsBig": (["nat"], "nat", steps, lambda n: 200 * steps(n), None),
    "Ending.digits": (["nat"], ARRAY, lambda n: [int(d) for d in str(n)[::-1]] if n else [], lambda n: room_for(0) + pushes(len(str(n))) + 2 * halvings(n), None),
    "Ending.nextPrime": (["nat"], "nat", next_prime, lambda n: CONS + 16, None),
    "Ending.outOfBoth": (["bare word"], "word", out_of_both, lambda n: 400, None),
    "Ending.outOfThree": (["bare word"], "word", out_of_three, lambda n: 400, None),
    "Ending.untilInside": (["bare word"], "word", until_inside, lambda n: 400, None),
    "Ending.allBelow": (["nat", ARRAY], ARRAY, all_below, lambda k, xs: room_for(0) + pushes(len(xs)) + sum(map(halvings, xs)), None),
    "Ending.turned": ([ARRAY], ARRAY, lambda xs: xs[::-1], lambda xs: room_for(len(xs)) * (len(xs) // 2), 0),
    "Ending.shrink": (["nat", ARRAY], "nat", shrink, lambda n, xs: 16 + 2 * adds(xs, 1), None),
    "Ending.merge": ([NATS] * 2, NATS, None, lambda xs, ys: 2 * CONS * (len(xs) + len(ys)), None),
    "Ending.firstSpace": ([("array", "letter")], ("option", "nat"), lambda xs: (xs.index(32),) if 32 in xs else None, lambda xs: 16, None),
    "Ending.path": (["nat", NATS], NATS, path, lambda n, seen: CONS * steps(n), None),
    "Ending.halfOfEven": (["nat"], ("option", "nat"), lambda n: (n // 2,), lambda n: 16 * (n + 1), None),
    "Ending.countDown": (["nat"], ("or text", "nat"), count_down, lambda n: 400, None),
    "Ending.halve": (["nat"] * 2, ("pair", "byte", "nat"), halve, lambda n, a: CONS + halvings(a), None),
    "Ending.countIO": (["nat"], ("or error", "nat"), lambda n: ("error", "13") if n > 10 and n % 3 == 1 else n if n <= 10 else 9 + n % 3 - 3 * (n % 3 > 1), lambda n: 16 + 200, None),
    "Ending.both": (["nat"], "nat", lambda n: steps(n) + (len(str(n)) if n else 0), lambda n: room_for(0) + pushes(len(str(n))) + 2 * halvings(n) + 200 * steps(n), None),
    "Ending.firstUpTo": (["nat", ARRAY], ("option", "nat"), lambda most, xs: next(((x,) for x in xs if x <= most), None), lambda most, xs: 16, None)}
NOT_IN_MAKING |= {n for n in MAKES if n.startswith("Ending.")}


def grown(deep, n):
    return None if deep == 0 else (grown(deep - 1, 2 * n % 2**64), n, grown(deep - 1, (2 * n + 1) % 2**64))


def to_right(t):
    out = None
    for x in in_order(t)[::-1]:
        out = (None, x, out)
    return out


def sum_below(xs, total):
    for x in xs:
        if x == 13:
            return "error", f"thirteen after {total}"
        total += x
    return total


def dealt(n, *hands):
    while n:
        hands = hands[1:] + ([n] + hands[0],)
        n -= 1
    return list(hands)


# `partial` functions, and what calls one.
MAKES |= {
    "Partly.steps": (["nat"], "nat", steps, lambda n: 200 * steps(n), None),
    "Partly.digits": (["nat", NATS], NATS, lambda n, out: [int(d) for d in str(n)] + out, lambda n, out: CONS * len(str(n)) + 2 * halvings(n), None),
    "Partly.grow": (["nat", "bare word"], "tree", grown, lambda deep, n: (32 + BOX) * 2**deep, None),
    "Partly.inOrder": (["tree", WORDS], WORDS, lambda t, rest: in_order(t) + rest, lambda t, rest: CONS * len(in_order(t)), None),
    "Partly.treeOf": (["nat"], WORDS, lambda deep: in_order(grown(deep, 1)), lambda deep: (32 + BOX + CONS) * 2**deep, None),
    "Partly.sort": ([NATS], NATS, sorted, lambda xs: 4 * CONS * (len(xs) + 1) ** 2, None),
    "Partly.toRight": (["tree"], "tree", to_right, lambda t: 64 * (2 * len(in_order(t)) + 1), None),
    "Partly.halves": (["nat", "bare word"], WORDS, lambda n, x: [x >> i for i in range(n)], lambda n, x: (CONS + BOX) * n, None),
    "Partly.sumBelow": ([NATS, "nat"], ("or text", "nat"), sum_below, lambda xs, total: 400 + 2 * CONS * len(str(total + sum(xs))) + 2 * halvings(total + sum(xs)) + len(xs) * (number_room(total + sum(xs), words_of(total + sum(xs)) + 1) + 16), None),
    "Partly.firstAbove": (["nat", ARRAY, "nat"], ("option", "nat"), lambda most, xs, i: next(((j,) for j in range(i, len(xs)) if most < xs[j]), None), lambda most, xs, i: 16, None),
    "Partly.isUp": ([ARRAY, "nat"], "answer", lambda xs, i: int(all(xs[j] <= xs[j + 1] for j in range(i, len(xs) - 1))), lambda xs, i: 0, None),
    "Partly.dealt": (["nat"] + [NATS] * 6, ("list", NATS), dealt, lambda n, *hands: CONS * (n + 6), None)}
NOT_IN_MAKING |= {n for n in MAKES if n.startswith("Partly.")}
# How many calls there can be inside of each other in one of those.
INSIDE = {"steps": lambda n: steps(n) + 1, "digits": lambda n, out: len(str(n)), "grow": lambda deep, n: deep + 1, "inOrder": lambda t, rest: deep(t) + 1, "treeOf": lambda d: d + 1, "sort": lambda xs: 2 * len(xs) + 2, "toRight": lambda t: 2 * len(in_order(t)) + 1, "halves": lambda n, x: n + 1,
          "sumBelow": lambda xs, total: len(xs) + 1, "firstAbove": lambda most, xs, i: len(xs) + 1, "isUp": lambda xs, i: len(xs) + 1, "dealt": lambda n, *hands: n + 1}


# Trees with any number of branches, `(0, n)` or `(1, [tree, …])`, and terms with a list of terms.
ROSE, TERM, ARGS = [("made", t) for t in ("rose", "term", "args")]
TYPES |= {"rose": [["nat"], [("list", ROSE)]], "term": [["nat"], ["nat", ARGS]], "args": [[], [TERM, ARGS]]}


def a_rose(deep):
    return (0, random.choice([random.randrange(9), LIMIT - 1, 10**30])) if deep == 0 or random.random() < 0.3 else (1, [a_rose(deep - 1) for _ in range(random.randrange(4))])


def a_term(deep):
    return (0, random.randrange(200)) if deep == 0 or random.random() < 0.3 else (1, random.randrange(20), some_args(deep - 1))


def some_args(deep):
    return (0,) if random.random() < 0.3 else (1, a_term(deep), some_args(deep))


def rose_deep(x):
    """How deep a tree is, or a list of trees. Each item of a list counts as one step down."""
    if isinstance(x, list):
        return max((i + 1 + rose_deep(t) for i, t in enumerate(x)), default=0)
    return 0 if x[0] == 0 else 1 + rose_deep(x[1])


def term_deep(x, args=False):
    if len(x) == 1 or (x[0] == 0 and not args):
        return 0
    return 1 + max(term_deep(x[1]), term_deep(x[2], True)) if args else 1 + term_deep(x[2], True)


def rose_sum(x):
    return sum(map(rose_sum, x)) if isinstance(x, list) else x[1] if x[0] == 0 else rose_sum(x[1])


def rose_turned(x):
    return [rose_turned(t) for t in x[::-1]] if isinstance(x, list) else (0, x[1] + 1) if x[0] == 0 else (1, rose_turned(x[1]))


def rose_count(x):
    """How many trees there are in it, with itself."""
    return sum(map(rose_count, x)) if isinstance(x, list) else 1 if x[0] == 0 else 1 + rose_count(x[1])


def adding(n):
    """How many boxes each step on the way to `n` can take, if every one of them adds something."""
    return number_room(n, words_of(n) + 1)


def rose_written(x):
    return [n for t in x for n in rose_written(t)] if isinstance(x, list) else [x[1]] if x[0] == 0 else [0, *rose_written(x[1]), 1]


def term_text(x):
    return f"x{x[1]}" if x[0] == 0 else f"f{x[1]}({args_text(x[2])})"


def args_text(x):
    return "" if len(x) == 1 else term_text(x[1]) + ("" if len(x[2]) == 1 else ", " + args_text(x[2]))


def rose_read(xs):
    if not xs:
        return (1, []), []
    if xs[0] == 0:
        kids, rest = roses_read(xs[1:])
        return (1, kids), rest
    return (0, xs[0]), xs[1:]


def roses_read(xs):
    out = []
    while xs and xs[0] != 1:
        t, xs = rose_read(xs)
        out.append(t)
    return out, xs[1:]


def tidied(xs):
    t, rest = rose_read(xs)
    return rose_written(t) + rest


def sums_inside(n):
    """The loop's turns count as calls inside of each other."""
    return 1 + max([i + sums_inside(i) for i in range(1, n)] + [max(n, 1)])


# Functions that call each other.
TERM_ROOM = lambda t: 2000 + 60 * len(term_text(t)) ** 2
MAKES |= {
    "Mutual.everyOther": ([NATS], NATS, lambda xs: xs[::2], lambda xs: CONS * len(xs), None), "Mutual.theOthers": ([NATS], NATS, lambda xs: xs[1::2], lambda xs: CONS * len(xs), None),
    "Mutual.Rose.total": ([ROSE, "nat"], "nat", lambda t, n: rose_sum(t) + n, lambda t, n: rose_count(t) * (80 + adding(rose_sum(t) + n)), None), "Mutual.totals": ([("list", ROSE), "nat"], "nat", lambda ts, n: rose_sum(ts) + n, lambda ts, n: rose_count(ts) * (80 + adding(rose_sum(ts) + n)), None),
    "Mutual.Rose.turned": ([ROSE], ROSE, rose_turned, lambda t: rose_count(t) * (40 + adding(rose_sum(t) + 1)), None),
    "Mutual.allTurned": ([("list", ROSE)] * 2, ("list", ROSE), lambda ts, out: rose_turned(ts) + out, lambda ts, out: rose_count(ts) * (40 + adding(rose_sum(ts) + 1)), None),
    "Mutual.Term.text": ([TERM], "text", term_text, TERM_ROOM, None), "Mutual.Args.text": ([ARGS], "text", args_text, lambda t: TERM_ROOM((1, 0, t)), None),
    "Mutual.read": ([NATS], ("pair", ROSE, NATS), rose_read, lambda xs: 100 * (len(xs) + 1), None), "Mutual.readAll": ([NATS], ("pair", ("list", ROSE), NATS), roses_read, lambda xs: 100 * (len(xs) + 1), None),
    "Mutual.write": ([ROSE, NATS], NATS, lambda t, rest: rose_written(t) + rest, lambda t, rest: 2 * CONS * rose_count(t), None),
    "Mutual.writeAll": ([("list", ROSE), NATS], NATS, lambda ts, rest: rose_written(ts) + rest, lambda ts, rest: 2 * CONS * rose_count(ts), None), "Mutual.tidy": ([NATS], NATS, tidied, lambda xs: 200 * (len(xs) + 2), None),
    "Mutual.sums": (["nat"], "nat", lambda n: 2 ** max(n - 1, 0), lambda n: 0, None),
    "Mutual.addUp": (["nat", NATS], ("option", "nat"), lambda fuel, xs: (fuel * len(xs),), lambda fuel, xs: 20 * (len(xs) + 1) * (40 + number_room(fuel, words_of(fuel) + 1)), None)}
NOT_IN_MAKING |= {n for n in MAKES if n.startswith("Mutual.")}
INSIDE |= {"everyOther": len, "theOthers": len, "Rose.total": lambda t, n: rose_deep(t), "totals": lambda ts, n: rose_deep(ts), "Rose.turned": rose_deep, "allTurned": lambda ts, out: rose_deep(ts), "Term.text": term_deep, "Args.text": lambda t: term_deep(t, True),
           "read": lambda xs: 2 * len(xs) + 2, "readAll": lambda xs: 2 * len(xs) + 2, "write": lambda t, rest: rose_deep(t) + 1, "writeAll": lambda ts, rest: rose_deep(ts) + 1, "tidy": lambda xs: 2 * len(xs) + 2, "sums": sums_inside,
           "addUp": lambda fuel, xs: len(xs) + 2 + 2 * max((x.bit_length() + 1 for x in xs), default=0)}
CATCHES = {
    "orNothing": ([WORDS], WORDS, lambda xs: [[x // 2 for x in xs], []], lambda xs: (CONS + BOX) * len(xs)),
    "orSame": ([WORDS], WORDS, lambda xs: [[x // 2 for x in xs], xs], lambda xs: (CONS + BOX) * len(xs)),
    "firstTwice": ([WORDS], WORDS, lambda xs: [xs[:1] + xs, None] if xs else [None], lambda xs: 2 * CONS + BOX),
    "fourTimes": ([WORDS], WORDS, lambda xs: [xs[:1] * 3 + xs, None] if xs else [None], lambda xs: 6 * CONS + 3 * BOX),
    "both": ([WORDS] * 2 + ["bare byte"], ("pair", WORDS, WORDS), both, lambda xs, ys, b: CONS * (2 * len(xs) + len(ys) + 1) + BOX * (len(xs) + len(ys))),
    "halfAndOne": ([("option", WORDS), WORDS], WORDS, lambda o, zs: half_and_one(o, zs), lambda o, zs: (CONS + BOX) * (2 * len(o[0] if o else []) + 1))}


def half_and_one(o, zs):
    if not o or not o[0]:
        return [[] if o else zs]
    return [[1] + [x // 2 for x in o[0]], [1] + o[0] * 2, *([zs] if zs else []), None]


def merge(xs, ys):
    out, xs, ys = [], xs[::-1], ys[::-1]
    while xs and ys:
        out.append(xs.pop() if xs[-1] <= ys[-1] else ys.pop())
    return out + xs[::-1] + ys[::-1]


# How many widths each of these gets first.
WIDE = {"Making." + n: 2 if n == "sideBySide" else 1 for n in ("wideSum", "wideMinus", "wideTimes", "wideUp", "wideNot", "sideBySide", "cutOut", "turnedBits", "ones", "topBit.any", "sameBits", "lessBits")}
# And in these there are two numbers of the same width.
WIDE_PAIRS = ["Making." + n for n in ("wideSum", "wideMinus", "wideTimes", "sameBits", "lessBits")]


def check_making(codes, without, call, blocks_memory, now, same_memory, on):
    """The same for functions that make new values, 400 times each, in a pool that's often too small. Whoever else has a part of the values, their values have to stay as they were."""
    done, ran_out, in_place, caught = 0, 0, 0, 0
    exactly(codes, [n if n in NOT_IN_MAKING else "Making." + n for n in [*MAKES, *CATCHES]], without, "that make values")
    few = lambda: random.choice([0, 1, 2, random.randrange(24)])
    any_ = {"word": anything, "bare word": anything, "in word": anything, "in usize": anything, "float": a_float, "in float": a_float, "bare float": lambda: usual(a_float()), "nat": lambda: random.choice([random.randrange(24), random.getrandbits(62), a_nat()]), "int": an_int, "byte": lambda: random.randrange(256), "bare byte": lambda: random.randrange(256), **{k + "day": lambda: random.randrange(7) for k in ("", "bare ", "in ")}, "bare answer": lambda: random.randrange(2), "in answer": lambda: random.randrange(2), "answer": lambda: random.randrange(2),
            **{k + "letter": lambda: ord(random.choice(["a", "z", "Q", "7", "é", "∀", "🎉", chr(random.randrange(128)), chr(random.randrange(0xD800)), chr(random.randrange(0xE000, 0x110000))])) for k in ("", "bare ", "in ")}, **{k + "four": FOUR for k in ("", "bare ", "in ")}, **{k + "two": TWO for k in ("", "bare ", "in ")},
            RULE: lambda: random.choice([(0, some("nat")), (1, some("nat"), *random.choices([0, 1], k=12))]),
            "text": lambda: "".join(random.choice("ab!7 é∀🎉") for _ in range(few())),
            "tree": lambda: tree(sorted({anything() for _ in range(few())}))}

    def some(kind):
        if kind in any_:
            return any_[kind]()
        if kind in (MAP, SET):
            # Small keys are in lists next to each other, and large ones anywhere.
            m = new_map(random.choice([0, 1, 3, 8]))
            for _ in range(random.randrange(12)):
                k, v = some("nat"), 0 if kind == SET else some("nat")
                m = put_in(m, k, v) if random.random() < 0.9 else drop_from(m, random.choice([k, *(k for x in m[1] for k, _ in things(x))]))
            return m
        if kind[0] == "option" and random.random() < 0.3:
            return None
        return [some(kind[1]) for _ in range(few())] if kind[0] in ("list", "array") else tuple(map(some, kind[1:]))

    for name, (stacks, code) in codes.items():
        name_ = name.removeprefix("Making.")
        gets, gives, what, room, new = MAKES[name_] if name_ in MAKES else (*CATCHES[name_], None)
        for _ in range(400):
            while True:
                xs = [some(k) for k in gets]
                if name in ("Making.copies", "Making.countTo", "Making.doubles", "Making.evens", "Making.evensInRow", "Making.stars", "Making.nones", "Making.fibs", "Making.factorials", "Making.factorialIn", "Making.factorialBy", "Making.manyWays", "Making.stepsFrom", "Making.fullOf", "Making.Bang.never", "Making.Bang.says", "Making.Bang.more", "Making.Bang.function"):
                    xs[0] = few()
                if name in ("Making.asFloats", "Making.belowToo", "Making.average", "Making.sizeInBits"):
                    near = lambda: random.choice([some("nat"), near_the_middle()]) * (random.choice([1, -1]) if name == "Making.belowToo" else 1)
                    xs[0] = near() if name == "Making.sizeInBits" else [near() for _ in range(random.randrange(5))]
                if name == "Making.readAs":
                    # Also the smallest and the largest ones, and numbers that are far too small or too large.
                    xs[0] = random.choice([0, 1, random.randrange(10**17), random.getrandbits(53), some("nat"), near_the_middle()])
                    xs[2] = random.choice([random.randrange(23), random.randrange(40), random.randrange(290, 350), 2048, 2049, 2**62 + 5])
                if name == "Making.emptyMap":
                    xs[0] = random.choice([few(), random.randrange(90)])
                if name in ("Making.putIn", "Making.lookIn", "Making.isIn", "Making.dropFrom") and random.random() < 0.6:
                    # A key that's there, or one that would be in the same list.
                    k = random.choice([k for x in xs[0][1] for k, _ in things(x)] or [xs[1]])
                    xs[1] = random.choice([k, k, k + len(xs[0][1])])
                if name in ("Making.timesSeen", "Making.asSet"):
                    xs[0] = [random.choice([x % 16, x]) for x in xs[0]]
                if name in ("Making.atPlace", "Making.putAt"):
                    xs[0] = xs[0] or [some("nat")]
                    xs[1] = random.randrange(len(xs[0]))
                if name == "Making.inSteps":
                    # Only a few turns, and it stops right at the end, just before it or just behind it.
                    xs[2] = xs[2] or 1
                    xs[1] = max(xs[0] + few() * xs[2] + random.randrange(-2, 3), 0) if random.random() < 0.8 else random.randrange(xs[0] + 1)
                if name == "Making.eachSoMany":
                    xs[1] = random.choice([1, 2, 3, xs[1] or 1])
                if name == "Making.stepsFrom":
                    # It gives up on a start that's too big for a word.
                    xs[2] = random.choice([few(), random.getrandbits(62)])
                if name in ("Making.firstTo", "Making.threes", "Making.smallDivisors", "Making.noDivisors"):
                    xs[0] = few()
                if name in ("Making.fewOf", "Making.restOf"):
                    xs[1] = few()
                if name == "Making.fromLarge" and xs[0]:
                    xs[1] = random.choice([xs[1], random.choice(xs[0]) + random.randrange(2)])
                if name == "Making.onlyA" and random.random() < 0.5:
                    xs[0] = "a" * few()
                if name == "Making.countedUp":
                    xs[0] = few()
                if name in ("Making.accented", "Making.wordsIn", "Making.turnedAround"):
                    xs[0] = "".join(random.choice("ab!7 é∀🎉eee,, ") for _ in range(few()))
                if name == "Making.thatStartWith" and xs[0] and random.random() < 0.8:
                    # The beginning of one of them, and sometimes with one letter more.
                    w = random.choice(xs[0])
                    xs[1] = w[:random.randrange(len(w) + 1)] + random.choice(["", "", "", "a"])
                if name in ("Making.sameBothWays", "Making.placesAlike") and random.random() < 0.8:
                    # The same from both ends, or all but for one place.
                    xs[0] = xs[0] + xs[0][::-1][random.randrange(2):]
                    if xs[0] and random.random() < 0.5:
                        xs[0][random.randrange(len(xs[0]))] = some("nat")
                if name == "Making.number?" and random.random() < 0.8:
                    xs[0] = "".join(random.choice("0123456789_" if random.random() < 0.3 else "0123456789") for _ in range(few()))
                if name in ("Making.power", "Making.raised", "Making.shifted"):
                    xs[1] = random.randrange(8) if name != "Making.shifted" else random.choice([few(), 64, random.randrange(100)])
                if name in ("Making.setAt", "Making.exchange", "Making.lookUp", "Making.bump", "Making.after", "Making.inRow") or name.startswith("Making.Bang.") and gets[0][0] in ("array", "list") and random.random() < 0.9:
                    # A place in the array, or one that's just behind it.
                    xs[1:] = [random.randrange(len(xs[0]) + 2) for _ in xs[1:]]
                if name == "Making.farDown":
                    # Lean can always say which bit of a number that is, also far behind the last one.
                    xs[1] = random.choice([few(), 61, 62, 63, 64, 124, random.randrange(200), random.randrange(2**20), 2**20])
                if name in ("Making.lettersFrom", "Making.letterThere", "Making.letterOrA", "Making.placeAfter"):
                    # A string of up to 23 bytes, and in it where a letter starts, or any other place.
                    xs[0] = "".join(c for i, c in zip(itertools.accumulate(len(c.encode()) for c in xs[0]), xs[0]) if i < 24)
                    xs[1] = random.choice([0, random.randrange(len(xs[0].encode()) + 2), random.choice([i for i, _ in places(xs[0])] or [0]), xs[1]])
                if gets[0] == SLICE:
                    # Two places where a letter starts or the text ends, and then more of those in between, counted from the first one.
                    text = xs[0][0]
                    ends = [i for i, _ in places(text)] + [len(text.encode())]
                    a, b = sorted(random.choices(ends, k=2))
                    xs = [(text, a, b)] + [random.choice([i for i in ends if a <= i <= b]) - a for _ in xs[1:]]
                if name == "Making.EvenOdd.count":
                    # There's a proof that it's a digit.
                    xs[1] = ord(random.choice("0123456789"))
                if name in ("Making.stretch?", "Making.other?"):
                    xs[1] = random.randrange(len(xs[0]) + 1)
                    xs[2] = random.choice([xs[1], random.randrange(len(xs[0]) + 1)])
                if name in ("Making.backFrom", "Making.backFromAny"):
                    xs[1] = random.randrange(len(xs[0]) + (1 if name == "Making.backFrom" else 3))
                if name == "Making.addUp" or name == "Making.sums" and random.random() < 0.7:
                    xs[1] = [some("nat") for _ in xs[0]]
                if name in ("Making.headAgain", "Making.trade"):
                    xs[0] = xs[0] or [some("nat")]
                if name in ("Making.itemAt", "Making.itemAtAny"):
                    xs[0] = xs[0] or [some("text")]
                    xs[1] = random.randrange(len(xs[0]) + (name == "Making.itemAtAny"))
                if name in ("Making.Part.both", "Making.ends"):
                    row = [some("nat") for _ in range(random.randrange(2, 7))]
                    i, j = sorted(random.sample(range(len(row)), 2))
                    xs = [(i, j), row] if name == "Making.Part.both" else [row, random.choice([i, j]), random.choice([j, j, len(row)])]
                if name == "Making.alone":
                    xs[0] = xs[0] or (some("text"),)
                if name in ("Making.smallName", "Making.nameOf"):
                    xs[0] = random.randrange(3 if name == "Making.smallName" else 6)
                if name in ("Making.trade", "Making.tradeAny"):
                    xs[1:3] = [random.randrange(len(xs[0]) + (name == "Making.tradeAny")) for _ in range(2)]
                if name in ("Making.oneIfSame", "Making.oneIfEqual", "Making.oneIfOther", "Making.samePair", "Making.sizeIfOther") and random.random() < 0.6:
                    xs[1] = xs[0]
                if name == "Making.dropSame" and xs[1] and random.random() < 0.7:
                    xs[0] = random.choice(xs[1])
                if name == "Making.insertVar":
                    xs[1] = sorted(xs[1])
                    xs[0] = random.choice([xs[0], *xs[1]])
                if name == "Making.fromCodes":
                    xs[0] = [random.choice([x, some("letter"), 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000]) for x in xs[0]]
                if name in ("Making.signsIn", "Making.startsWith") and random.random() < 0.7:
                    xs[0] = [ord(random.choice("+-∀0x" if name == "Making.signsIn" else "00xy")) for _ in xs[0]]
                if name == "Making.monthOf" and random.random() < 0.7:
                    xs[0] = random.choice(["jan", "feb", "märz", "mars", "ja", "jan!"])
                if name == "Making.otherIds" and xs[0] and random.random() < 0.7:
                    xs[1] = random.choice(xs[0])
                if name in ("Making.before", "Making.whereIs") and xs[0] and random.random() < 0.7:
                    xs[1] = random.choice(xs[0])
                if name in ("Making.ask", "Making.askSmall"):
                    xs[0] = random.randrange(7)
                    xs[-1] = random.choice([xs[-1], xs[1], xs[1] + 1, abs(xs[1] - 1)]) if name == "Making.ask" else random.choice([xs[-1], 999, 1000, 1001, 2000])
                if name == "Making.weave":
                    # Mostly it gets as far as some list that has nothing left.
                    xs[0] = random.randrange(24)
                if name == "Making.intAsk":
                    xs = [random.randrange(7), xs[1], random.choice([xs[2], xs[1], xs[1] - 1, -xs[1]])]
                if name == "Making.turnFront":
                    xs = [[some("nat") for _ in range(3)]]
                if name == "Making.sameOr" and random.random() < 0.5:
                    xs[1] = xs[0]
                if name == "Making.without" and xs[0] and random.random() < 0.7:
                    xs[1] = random.choice(xs[0])
                if name in ("Making.notZero", "Making.bothOf"):
                    xs = [x if random.random() < 0.7 else 0 for x in xs]
                if name in ("Making.halvesOf", "Making.allNotZero", "Making.beforeZero", "Making.arrayNotZero"):
                    # Half of the time there's a 0 somewhere.
                    xs[0] = [x or 1 for x in xs[0]]
                    if xs[0] and random.random() < 0.5:
                        xs[0][random.randrange(len(xs[0]))] = 0
                if name.startswith("Ending."):
                    # These loops go on until something is small, and that shouldn't take thousands of turns.
                    few_turns = {"stepsBig": 10**6, "outOfBoth": 30, "outOfThree": 30, "untilInside": 1000, "nextPrime": 3000, "shrink": 300, "path": 20, "countDown": 60, "countIO": 60, "both": 10**6}
                    if name_[7:] in few_turns:
                        xs[0] = random.randrange(few_turns[name_[7:]])
                    if name_ == "Ending.firstUpTo":
                        xs[0] = random.choice([xs[0]] + xs[1])
                    if name_ == "Ending.halfOfEven":
                        xs[0] = 2 * few() % 24
                    if name_ == "Ending.firstSpace" and random.random() < 0.7:
                        xs[0] = [random.choice([x, 32]) for x in xs[0]]
                if name == "Making.kindOf" and random.random() < 0.7:
                    xs[0] = [random.choice([0, -1, 5, -7]) for _ in range(random.randrange(3))]
                if name == "Making.takenApart" and random.random() < 0.7:
                    xs[0] = [random.choice([0, 1, -1, 2, -2, some("int")])]
                if name in ("Making.placeOf", "Making.openCount", "Making.noZ"):
                    # Often a letter that the function knows, and a place in the array.
                    xs[0] = [random.choice([x, *map(ord, "z()")]) for x in xs[0]]
                    if name == "Making.placeOf":
                        xs[1] = random.randrange(len(xs[0]) + 2)
                if name == "Making.upToTwo":
                    xs[0] = xs[0][:random.randrange(5)]
                if name == "Making.threeLess" and xs[0] and random.random() < 0.7:
                    xs[0] = (random.randrange(6),)
                if name == "Making.aboveThree":
                    xs[0] += 4
                if name == "Making.frontOf":
                    xs[0] = xs[0] or [some("nat")]
                if name.startswith("Partly."):
                    if name_[7:] in ("steps", "grow", "treeOf"):
                        # There's one page for the stack here, and 97 already takes 118 calls inside of each other.
                        xs[0] = random.choice([n for n in range(900) if steps(n) < 80]) if name_[7:] == "steps" else random.randrange(7)
                    if name_ == "Partly.halves":
                        xs[0] = random.randrange(24)
                    if name_ == "Partly.digits":
                        xs[0] %= 10**180
                    if name_ == "Partly.dealt":
                        xs[0] = random.randrange(20)
                    if name_ == "Partly.firstAbove":
                        xs[0], xs[2] = random.choice([xs[0]] + xs[1]), random.randrange(4)
                    if name_ == "Partly.isUp":
                        xs = [sorted(xs[0]) if random.random() < 0.7 else xs[0], random.randrange(4)]
                    if name_ == "Partly.sumBelow":
                        xs[0] = [13 if random.random() < 0.1 else x for x in xs[0]]
                if name.startswith("Mutual."):
                    # All of it goes on the one page for the stack, and there it can only be so deep.
                    xs = [a_rose(3) if k == ROSE else [a_rose(2) for _ in range(random.randrange(4))] if k == ("list", ROSE) else a_term(3) if k == TERM else some_args(2) if k == ARGS else x for k, x in zip(gets, xs)]
                    if name_[7:] in ("read", "readAll", "tidy"):
                        xs[0] = [random.choice([0, 0, 1, x]) for x in xs[0]][:16]
                    if name_ == "Mutual.sums":
                        xs[0] = random.randrange(8)
                    if name_ == "Mutual.addUp":
                        xs[1] = [x % random.choice([1, 3, 200]) for x in xs[1]][:12]
                if name == "Making.pair":
                    xs = [random.randrange(256), random.randrange(2)]
                if name == "Making.both":
                    xs[2] = random.randrange(4)
                if name == "Making.insert" and random.random() < 0.3 and xs[0]:
                    xs[1] = random.choice(in_order(xs[0]))
                if name in WIDE:
                    # The first one or two are widths, and then come numbers that are this wide. What's left is a number of bits.
                    widths = WIDE[name]
                    for i in range(widths):
                        w = few() if name == "Making.ones" else random.choice([few(), 62, 63, 64, 65, random.randrange(130)])
                        xs[i] = w
                        for j in range(widths + i, len(xs) if name in WIDE_PAIRS else widths + i + 1):
                            xs[j] = random.choice([0, 2**w - 1, 2**w >> 1, random.getrandbits(w), random.getrandbits(w)])
                    if name in ("Making.wideUp", "Making.turnedBits", "Making.cutOut"):
                        xs[2:] = [random.choice([few(), 64, random.randrange(130)]) for _ in xs[2:]]
                if name in ("Making.clockTimes", "Making.clockBack"):
                    xs[0] = xs[0] or 1
                    xs[1:] = [random.choice([x % xs[0], xs[0] - 1]) for x in xs[1:]]
                known = {"often": random.choice([0, 0, 0.3, 1])}
                words = [x if k[:4] == "bare" else build(k, x, known) for k, x in zip(gets, xs)]
                # Somebody else may have some of these values, or a part of one.
                others = [(k, x) for k, x in zip(gets, xs) if not k[:4] == "bare" and random.random() < 0.5] if known["often"] else []
                others = [(k, x[random.randrange(len(x) + 1):] if k[0] == "list" else x) for k, x in others for _ in range(random.randrange(1, 3))]
                others += [(WORDS, some(WORDS))] * random.randrange(2)
                theirs = [build(k, x, known) for k, x in others]
                alone = known["often"] == 0
                most = room(*xs)
                unused = random.choice([0, 8, most // 16 * 8, most, most, most + 8 * random.randrange(9)])
                try:
                    pool = Pool(blocks_memory, [w for w, k in zip(words, gets) if not k[:4] == "bare"] + theirs, unused)
                    break
                except MemoryError:
                    pass
            sizes = [len(x) if isinstance(x, list) else deep(x) if k == "tree" else x for k, x in zip(gets, xs) if k == "tree" or k == "nat" or k[0] == "list"]
            if name == "Making.lettersFrom":
                sizes = [len(xs[0].encode()), xs[1]]
            m, n = [s if s < 24 else 0 for s in (sizes + [0, 0])[:2]]
            if name.startswith(("Partly.", "Mutual.")):
                m, n = 0, -(-INSIDE[name_[7:]](*xs) // 8)
            # These look at the note, to see how much of the stack is left.
            spare = 3584 if name in ("Making.build", "Making.listed") else 0
            pool.put(BLOCKS + NOTE, spare.to_bytes(8, "little"))
            before = bytes(blocks_memory)
            w = call(name, max(stacks[24 * m + n], spare), code, BLOCKS, *map(pool.where, words))[0]
            blocks_memory[:] = now()
            same_memory(name)
            if pool.word(BLOCKS + NOTE) != spare:
                sys.exit(f"{name} didn't put the note back the way it was.")
            theirs = [pool.where(t) for t in theirs]
            pool.right(name, theirs + [w] * (w != 0))
            if [pool.read(k, t) for t, (k, _) in zip(theirs, others)] != [x for _, x in others]:
                sys.exit(f"{name} changed a value that isn't its own.")
            mine = [False] * SIZE
            for a, size in [(BLOCKS, DESK), *pool.tiles]:
                mine[a - BLOCKS:a - BLOCKS + size] = [True] * size
            if any(b != c and not i for b, c, i in zip(before, blocks_memory, mine)):
                sys.exit(f"{name} changed something outside of the pool.")
            can = (what or merge)(*xs)
            if name_ in CATCHES:
                got = pool.read(gives, w) if w else None
                if got not in can or (unused >= most and got != can[0]):
                    sys.exit(f"{name} gave a wrong answer.")
                caught += got != can[0] and got is not None
            elif w == 0:
                ran_out += 1
                # Each level of a tree can take 256 boxes of the stack, and the last one wants 1280.
                if unused >= most and not (spare and deep(can) > 8):
                    sys.exit(f"{name} said that memory ran out, and there was enough.")
            elif pool.read(gives, w) != can:
                sys.exit(f"{name} gave a wrong answer.")
            elif alone and new is not None:
                in_place += 1
                if pool.left() < unused - (new(*xs) if callable(new) else new):
                    sys.exit(f"{name} took new memory, and nobody else had the values.")
            done += 1
    if not 300 < ran_out < done // 2 or in_place < 1000 or caught < 100:
        sys.exit(f"That wasn't a good test: memory ran out {ran_out} times.")
    print(f"{len(codes)} functions that make values ({', '.join(f'{n} {len(c)}' for n, (_, c) in codes.items())} bytes): right {done} times {on}. Memory ran out in {ran_out} of them, every count was "
          f"right afterwards, and no memory was lost or free twice. {in_place} times nobody else had the values, and then it needed no new memory at all. {len(CATCHES)} "
          f"of the functions can catch the error, and that happened {caught} times.")


# One whole part of Lean needs more memory than the rest: that much, and a taller stack.
WHOLE, WHOLE_SIZE, TOWER, TOWER_SIZE = 0x7280000000, 2**20, 0x7290000000, 2**18


def read_made(text):
    """A value the way the Lean scripts write it: the number of the constructor, and then what's in it."""
    value = lambda x: tuple(map(value, x)) if isinstance(x, list) else x
    return value(json.loads(text))


def check_algebra(codes, cases, call, blocks_memory, now, same_memory, on):
    """The algebra behind `grind`, from Lean itself: a formula goes in, and it comes back multiplied out and in order. The formulas come from Lean, and so do the right answers, which are those of the
    very same function when Lean compiles it. Now and then the memory or the stack is too small, and somebody else may have the formula too, or a part of it."""
    ran_out, products, longest = 0, 0, 0
    name = "Lean.Grind.CommRing.Expr.toPoly"
    exactly(codes, {name}, set(), "from Lean itself")
    (least,), code = codes[name]
    for formula, right in cases:
        known = {"often": random.choice([0, 0, 0.3, 1])}
        w = build(FORMULA, formula, known)
        parts = [formula] + [y for y in formula[1:] if isinstance(y, tuple)]
        others = [(FORMULA, x) for x in random.sample(parts, random.randrange(len(parts) + 1))] if known["often"] else []
        theirs = [build(k, x, known) for k, x in others]
        # Half of it is more than any of these needs.
        most, tallest = WHOLE_SIZE // 2, TOWER_SIZE // 2
        unused, spare = random.choice([(most, tallest)] * 3 + [(random.randrange(200) * 8, tallest), (most, random.randrange(200) * 16)])
        pool = Pool(blocks_memory, [w] + theirs, unused, WHOLE)
        pool.put(WHOLE + NOTE, spare.to_bytes(8, "little"))
        before = bytes(blocks_memory)
        out = call(name, max(least, spare), code, WHOLE, pool.where(w))[0]
        blocks_memory[:] = now()
        same_memory(name)
        theirs = [pool.where(t) for t in theirs]
        pool.right(name, theirs + [out] * (out != 0))
        if [pool.read(k, t) for t, (k, _) in zip(theirs, others)] != [x for _, x in others]:
            sys.exit(f"{name} changed a value that isn't its own.")
        if pool.word(WHOLE + NOTE) != spare:
            sys.exit(f"{name} didn't put the note back the way it was.")
        at_ = WHOLE + DESK
        for a, size in [*pool.tiles, (WHOLE + len(blocks_memory), 0)]:
            if before[at_ - WHOLE:a - WHOLE] != blocks_memory[at_ - WHOLE:a - WHOLE]:
                sys.exit(f"{name} changed something outside of the pool.")
            at_ = a + size
        if out == 0:
            ran_out += 1
            if (unused, spare) == (most, tallest):
                sys.exit(f"{name} said that memory ran out, and there was enough.")
        elif pool.read(SUM, out) != right:
            sys.exit(f"{name} gave another answer than Lean's own code.")
        else:
            n, rest = 0, right
            while rest[0] == 1:
                n, rest = n + 1, rest[3]
            products, longest = products + n, max(longest, n)
    if not len(cases) // 20 < ran_out < len(cases) // 2:
        sys.exit(f"That wasn't a good test: memory or the stack ran out {ran_out} times.")
    print(f"{name}, a whole part of Lean itself ({len(code)} bytes): the same answer as Lean's own code for {len(cases) - ran_out} formulas {on}, with {products} products in all, and up to {longest} in one. For "
          f"{ran_out} others memory or the stack ran out. Every count was right afterwards.")


def check_kept(codes, cases, call, blocks_memory, now, same_memory, on):
    """Functions that look into Lean's own names, levels and expressions, most of them from Lean itself. The values come from Lean, each with the number that Lean worked out for it, and so do the right
    answers, which are those of the same functions when Lean compiles them. Many of the values have parts in common, and somebody else may have some of them too."""
    done, ran_out, limits, most = collections.Counter(), 0, 0, 800
    for value, answers in cases:
        high = answers.pop("high", ["", 0])[1]
        for name, (kind, right, *more) in answers.items():
            stacks, code = codes[name]
            known = {"often": random.choice([0, 0.5, 1])}
            args = [x if isinstance(x, int) else build("kept", x, known) for x in (value, *more)]
            theirs = [build("kept", x, known) for x in random.sample([value, *value.get("links", ())], random.randrange(2)) if known["often"]]
            pool = Pool(blocks_memory, [w for w, x in zip(args, (value, *more)) if not isinstance(x, int)] + theirs, unused := random.choice([0, 8, 64, most]), WHOLE)
            words = [pool.where(w) for w in args]
            stack = stacks[min(high, len(stacks) - 1)]
            if kind == "register":
                # It only looks, so all of the memory stays as it was.
                if not number(call(name, stack, code, *words), right):
                    sys.exit(f"{name} gave another answer than Lean's own code.")
                same_memory(name)
            else:
                before = bytes(blocks_memory)
                w = call(name, stack, code, WHOLE, *words)[0]
                blocks_memory[:] = now()
                same_memory(name)
                theirs = [pool.where(t) for t in theirs]
                pool.right(name, theirs + [w] * (w != 0))
                if kind == "limit":
                    # Lean's own code would stop the whole program here.
                    if w != 0:
                        sys.exit(f"{name} gave an answer, and Lean's own code has none.")
                    limits += 1
                elif w == 0:
                    ran_out += 1
                    if unused == most:
                        sys.exit(f"{name} said that memory ran out, and there was enough.")
                elif not (pool.is_kept(w, right) if kind == "same" else w == bare(right)):
                    sys.exit(f"{name} gave another answer than Lean's own code.")
                at_ = WHOLE + DESK
                for a, size in [*pool.tiles, (WHOLE + len(blocks_memory), 0)]:
                    if before[at_ - WHOLE:a - WHOLE] != blocks_memory[at_ - WHOLE:a - WHOLE]:
                        sys.exit(f"{name} changed something outside of the pool.")
                    at_ = a + size
            done[name] += 1
    if set(done) != set(codes) or min(done.values()) < 100:
        sys.exit("Not every function that looks into Lean's own values was tried.")
    if not 100 < ran_out < done.total() // 4:
        sys.exit(f"That wasn't a good test: memory ran out {ran_out} times.")
    if not limits:
        sys.exit("That wasn't a good test: nothing was too large.")
    print(f"{len(codes)} functions that look into Lean's own names, levels and expressions, or make new ones ({', '.join(f'{n} {len(c)}' for n, (_, c) in codes.items())} bytes): the same answers as Lean's own code, "
          f"{done.total()} times {on}. Memory ran out in {ran_out} of them, never when there was enough. In {limits} more, there was a number that's too large for Lean's own code, and they gave up. Every count was right afterwards.")


def push(r, x):
    r.it = [x] + r.it


def push_both(r, s, x):
    push(r, x)
    push(s, x + 1)
    return r.it


def exchange_refs(r, s):
    xs = r.it
    ys, s.it = s.it, xs
    r.it = ys
    return 0


def add_all(r, xs):
    for x in xs:
        r.it += x
    return 0


def push_steps(r, xs, k):
    for i in range(0, len(xs), k + 1):
        push(r, i)
    return 0


def push_items(r, xs):
    for x in xs:
        push(r, x)
    return 0


def keep_last(r, xs):
    for x in xs:
        if x == 0:
            return "error", "zero"
        r.it = x
    return ([0] + xs)[-1]


def or_nothing(r, x):
    push(r, x)
    if x == 0:
        push(r, 1)
    return r.it


def behind(r):
    push(r, 5)
    return Box(r)


def counted(xs, r):
    r.it += 1
    return [r.it] + xs


def take_out(r):
    if not r.it:
        return "error", (18, "empty")
    x, r.it = r.it[0], r.it[1:]
    return x


def take_two(r):
    x = take_out(r)
    if isinstance(x, tuple):
        return "error", (1, x[1])
    y = take_out(r)
    if isinstance(y, tuple):
        return "error", (1, y[1])
    return ("error", (0, x)) if y == 0 else x + y


def or_start(r):
    x = take_out(r)
    if isinstance(x, tuple):
        r.it = [7]
        return []
    return [x, x]


def always(r, s):
    x = take_out(r)
    s.it = [1] + s.it
    return x


def take_in_core(r, context, state):
    x = take_out(r)
    return ("error", (0, context[2], (0, (0, (3, "there's nothing left"), 1)))) if isinstance(x, tuple) else x


def tick(xs, n, context, state):
    n.it += 1
    return [n.it] + xs


def no_marks(xs, context, state, core, core_state):
    s = state.it
    state.it = s[:2] + (1,) + s[3:]
    return [0] + xs


def what_is_in(r, ys):
    if r.it[0] == 2:
        return r.it[1]
    r.it = (3,)
    return ys


def five_or_less(r, ys):
    x = r.it
    if x == (1, 5) and not ys:
        r.it = (0,)
        return [5]
    return x[1] if x[0] == 2 else ys


def swap_marks(r, new):
    n, old = r.it
    r.it = n + 1, new
    return old


# What `CoreM` and `MetaM` get: their settings, and a reference with their state. The functions here only look at a few parts of those, so the others can be anything.
CORE = [("cell", "any", "nat", "any", *["in answer"] * 5), ("ref", ("cell", *["any"] * 10))]
META = [("cell", *["any"] * 7, *["in answer"] * 4), ("ref", ("cell", *["any"] * 5)), *CORE]

# Functions that work with references: what they get, what the answer is, what they do, and how much room they can need. Here they really do it, one step after the other, so afterwards the same has to be in the references there.
LISTED, NUMBERED = ("ref", NATS), ("ref", "nat")
REFS = {
    "push": ([LISTED, "nat"], ("plain", "nat"), lambda r, x: push(r, x) or 0, lambda r, x: CONS),
    "fresh": ([NATS], ("plain", LISTED), Box, lambda xs: BOX),
    "pushBoth": ([LISTED, LISTED, "nat"], ("plain", NATS), push_both, lambda r, s, x: 2 * CONS + adds([x], 1)),
    "exchange": ([LISTED, LISTED], ("plain", "nat"), exchange_refs, lambda r, s: 0),
    "addAll": ([NUMBERED, NATS], ("plain", "nat"), add_all, lambda r, xs: sum_room(r.it, *xs)),
    "pushEvens": ([LISTED, NATS], ("plain", "nat"), lambda r, xs: push_steps(r, xs, 1), lambda r, xs: CONS * len(xs[::2])),
    "pushSteps": ([LISTED, NATS, "nat"], ("plain", "nat"), push_steps, lambda r, xs, k: CONS * len(xs[::k + 1]) + adds([k], 1)),
    "pushEach": ([LISTED, NATS], ("plain", "nat"), lambda r, xs: push_steps(r, xs, 0), lambda r, xs: CONS * len(xs)),
    "pushItems": ([LISTED, ARRAY], ("plain", "nat"), push_items, lambda r, xs: CONS * len(xs)),
    "keepLast": ([NUMBERED, NATS], ("or error", "nat"), keep_last, lambda r, xs: 72 if 0 in xs else 16),
    "orNothing": ([LISTED, "nat"], ("or error", NATS), or_nothing, lambda r, x: 104 if x == 0 else 40),
    "own": ([NATS], ("plain", NATS), lambda xs: [8, 7] + xs, lambda xs: BOX + 2 * CONS),
    "behind": ([LISTED], ("plain", ("ref", LISTED)), behind, lambda r: BOX + CONS),
    "counted": ([NATS, NUMBERED], ("plain", NATS), counted, lambda xs, r: CONS + adds([r.it], 1)),
    "takeOut": ([LISTED], ("out", IO_ERROR, "nat"), take_out, lambda r: 72),
    "takeTwo": ([LISTED], ("out", OOPS, "nat"), take_two, lambda r: 176 + sum_room(*(r.it + [0, 0])[:2])),
    "asValue": ([LISTED], ("plain", ("except", IO_ERROR, "nat")), take_out, lambda r: 88),
    "orStart": ([LISTED], ("plain", NATS), or_start, lambda r: 144 + 2 * sum_room(1, *r.it[:1])),
    "always": ([LISTED, LISTED], ("out", IO_ERROR, "nat"), always, lambda r, s: 96),
    "ask": ([NUMBERED, *CORE], ("out", EXCEPTION, "nat"), lambda r, *core: r.it, lambda *xs: 16),
    "takeInCore": ([LISTED, *CORE], ("out", EXCEPTION, "nat"), take_in_core, lambda *xs: 224),
    "tick": ([NATS, NUMBERED, *CORE], ("out", EXCEPTION, NATS), tick, lambda xs, n, *core: 40 + adds([n.it], 1)),
    "waiting": (META, ("out", EXCEPTION, "any"), lambda context, state, *core: state.it[3], lambda *xs: 16),
    "noMarks": ([NATS, *META], ("out", EXCEPTION, NATS), no_marks, lambda *xs: 88),
    "whatIsIn": ([("ref", THING), NATS], ("plain", NATS), what_is_in, lambda *xs: 0),
    "fiveOrLess": ([("ref", THING), NATS], ("plain", NATS), five_or_less, lambda *xs: 24),
    "swapMarks": ([("ref", ("pair", "nat", NATS)), NATS], ("plain", NATS), swap_marks, lambda r, new: 24 + adds([r.it[0]], 1))}


def some(kind, depth=0):
    """Any value of this kind."""
    if kind == "nat":
        return random.choice([0, random.randrange(24), random.getrandbits(62), a_nat()])
    if kind == "any":
        return random.randrange(4) if depth == 3 or random.random() < 0.5 else (random.randrange(9), tuple(some("any", depth + 1) for _ in range(random.randrange(3))), tuple(random.randbytes(random.choice([8, 8, 16]))))
    if kind == THING:
        return random.choice([(0,), (1, 5), (1, some("nat")), (2, some(NATS)), (3,)])
    if kind[0] in ("cell", "pair"):
        return tuple(random.randrange(2) if k == "in answer" else some(k) for k in kind[1:])
    return Box(some(kind[1])) if kind[0] == "ref" else [some(kind[1]) for _ in range(random.choice([0, 1, 2, random.randrange(24)]))]


def in_lean(kind, x):
    """A value that Lean wrote down."""
    if kind[0] == "ref":
        return Box(in_lean(kind[1], x))
    return tuple(in_lean(k, y) for k, y in zip(kind[1:], x)) if kind[0] == "pair" else tuple(x) if kind == THING else x


def check_inside(lines):
    """`REFS` says what the functions with references do. Lean's own compiler has to say the same about the ones that do a step of one kind inside of another."""
    done = collections.Counter()
    # Lean writes down what's in an error, and not what's around that. For `noMarks` it leaves the state out.
    short = {"takeOut": lambda e: e[1], "asValue": lambda e: e[1], "always": lambda e: e[1], "takeTwo": lambda e: e[1] if e[0] == 0 else e[1][1], "takeInCore": lambda e: e[2][1][1][1]}
    same = lambda x: json.loads(json.dumps(x))
    for name, args, right in lines:
        gets, _, what, _ = REFS[name]
        args = iter(json.loads(args))
        xs = [some(k) if k in META else in_lean(k, next(args)) for k in gets]
        got = what(*xs)
        if isinstance(got, tuple) and got[0] == "error":
            got = "error", short[name](got[1])
        if same([got] + [plain(x)[1] for k, x in zip(gets, xs) if k[0] == "ref" and k not in META]) != json.loads(right):
            sys.exit(f"{name} does something else in Lean than this script thinks.")
        done[name] += 1
    if len(done) != 12 or min(done.values()) < 40:
        sys.exit("Lean didn't say what the functions with a step inside of another do.")
    print(f"What this script thinks about {len(done)} functions that do a step of one kind inside of another is what Lean's own compiled code does, {done.total()} times.")


def check_refs(codes, without, call, blocks_memory, now, same_memory, on):
    """The same for functions that work with references, 400 times each. Two references can be the same one, and others may have them too. Afterwards everybody has to see what was written."""
    done, ran_out, same = 0, 0, 0
    exactly(codes, {"Refs." + n for n in REFS}, without, "with references")
    for name, (stacks, code) in codes.items():
        gets, gives, what, room = REFS[name.removeprefix("Refs.")]
        for _ in range(400):
            while True:
                xs = [some(k) for k in gets]
                if gets[:2] == [LISTED, LISTED] and random.random() < 0.3:
                    xs[1] = xs[0]
                known = {"often": random.choice([0, 0.3, 1])}
                words = [build(k, x, known) for k, x in zip(gets, xs)]
                others = [(k, x) for k, x in zip(gets, xs) for _ in range(random.randrange(3))] + [(NATS, x.it) for k, x in zip(gets, xs) if k == LISTED and random.random() < 0.3]
                theirs = [build(k, x, known) for k, x in others]
                unused = random.choice([0, 16, 32, 48, 8 * random.randrange(60), 4096, 4096])
                try:
                    pool = Pool(blocks_memory, words + theirs, unused)
                    break
                except MemoryError:
                    pass
            m, n = [len(x) for x in xs if isinstance(x, list)][:1] + [0], 0
            most = room(*xs)
            before, was = bytes(blocks_memory), [plain(x) for _, x in others]
            w = call(name, stacks[24 * m[0] + n], code, BLOCKS, *map(pool.where, words))[0]
            blocks_memory[:] = now()
            same_memory(name)
            theirs = [pool.where(t) for t in theirs]
            pool.right(name, theirs + [w] * (w != 0))
            now_ = lambda: [plain(x) if k[0] == "ref" else old for (k, x), old in zip(others, was)]
            on_the_way = [now_()]
            Box.wrote = lambda: on_the_way.append(now_())
            wanted, got = what(*xs), [pool.read(k, t) for t, (k, _) in zip(theirs, others)]
            Box.wrote = None
            # Without enough memory, it can stop anywhere on the way. Then what's in the references is what it had written until then. Everything else is as it was.
            if got not in (on_the_way if w == 0 else [now_()]):
                sys.exit(f"After {name}, somebody sees the wrong thing.")
            mine = [False] * SIZE
            for a, size in [(BLOCKS, DESK), *pool.tiles]:
                mine[a - BLOCKS:a - BLOCKS + size] = [True] * size
            if any(b != c and not i for b, c, i in zip(before, blocks_memory, mine)):
                sys.exit(f"{name} changed something outside of the pool.")
            if w == 0:
                ran_out += 1
                if unused >= most:
                    sys.exit(f"{name} said that memory ran out, and there was enough.")
            elif pool.read(gives, w) != plain(wanted):
                sys.exit(f"{name} gave a wrong answer.")
            same += len(xs) > 1 and xs[0] is xs[1]
            done += 1
    if not 100 < ran_out < done // 2 or same < 100:
        sys.exit(f"That wasn't a good test: memory ran out {ran_out} times, and {same} times two references were the same one.")
    print(f"{len(codes)} functions that work with references ({', '.join(f'{n} {len(c)}' for n, (_, c) in codes.items())} bytes): right {done} times {on}, and everybody saw what was written. Memory ran out in {ran_out} of them, "
          f"never when there was enough, and what it had written until then was in the references. {same} times two references were the same one.")


def check_handed(codes, without, call, beside, blocks_memory, now, same_memory, on):
    """The same for functions that get another function, and only find out which one when they run. `beside` puts the code of all of those next to the function's own, and says where each one is."""
    done, ran_out, called = 0, 0, collections.Counter()
    others = {n: codes["Handed." + n][1] for n in HANDED}
    # `check_fresh` runs the ones in `TAKES`.
    exactly(codes, {"Handed." + n for n in [*HANDS, *HANDED]} | {n for n in TAKES if n.startswith("Handed.")}, without, "that get a function")
    few = lambda: random.choice([0, 1, 2, random.randrange(9)])
    some = {"word": anything, "nat": lambda: random.randrange(9), "bare byte": lambda: random.randrange(2), WORDS: lambda: [anything() for _ in range(few())], NATS: lambda: [random.randrange(99) for _ in range(few())]}

    def one_of(names):
        name = random.choice(names)
        return name, some[HANDED[name][0]]()

    def is_one(k):
        return k in (LISTS, MAYBE, NAT)

    def argument(k):
        if is_one(k):
            return one_of(k)
        if k == ("option", "function"):
            return random.choice([None, (one_of(LISTS),)])
        return [one_of(k[1]) for _ in range(few())] if k[0] == "list" and is_one(k[1]) else some[k]()

    for name_, (gets, gives, what, room) in HANDS.items():
        name = "Handed." + name_
        kinds = ["function" if is_one(k) else ("list", "function") if k[0] == "list" and is_one(k[1]) else k for k in gets]
        for _ in range(400):
            stacks, code = codes[name]
            least, most_ = (0, 0) if name_ == "oneEach" else stacks
            # If it calls one of those, it also gets how much of the stack they may use.
            asks = least != most_
            # One that calls itself in the middle takes 256 off each time.
            enough = 3584 if name_ == "table" else 1536
            spare = random.choice([0, 1264]) if asks and random.random() < 0.05 else enough
            stack = max(least, spare) if asks else least
            code, addresses = beside(name, code, others)
            ADDRESSES.clear()
            ADDRESSES.update(addresses)
            while True:
                xs = [argument(k) for k in gets]
                known = {"often": random.choice([0, 0, 0.3, 1])}
                words = [x if k == "bare byte" else build(k, x, known) for k, x in zip(kinds, xs)]
                # Somebody else may have the same function too.
                theirs = [(k, x, w) for k, x, w in zip(kinds, xs, words) if isinstance(w, Cell) and random.random() < 0.3]
                most = room(*xs)
                unused = random.choice([0, 8, most // 16 * 8, most, most, most + 8 * random.randrange(9)])
                try:
                    pool = Pool(blocks_memory, [w for w, k in zip(words, kinds) if k != "bare byte"] + [w for _, _, w in theirs], unused)
                    break
                except MemoryError:
                    pass
            if name_ == "oneEach":
                stack = stacks[len(xs[0])]
            pool.put(BLOCKS + NOTE, spare.to_bytes(8, "little"))
            before = bytes(blocks_memory)
            w = call(name, stack, code, BLOCKS, *map(pool.where, words))[0]
            blocks_memory[:] = now()
            same_memory(name)
            held = [(k, x, pool.where(c)) for k, x, c in theirs]
            pool.right(name, [c for _, _, c in held] + [w] * (w != 0))
            if any(pool.read(k, c) != x for k, x, c in held):
                sys.exit(f"{name} changed a value that isn't its own.")
            if pool.word(BLOCKS + NOTE) != spare:
                sys.exit(f"{name} didn't put the note back the way it was.")
            mine = [False] * SIZE
            for a, size in [(BLOCKS, DESK), *pool.tiles]:
                mine[a - BLOCKS:a - BLOCKS + size] = [True] * size
            if any(b != c and not i for b, c, i in zip(before, blocks_memory, mine)):
                sys.exit(f"{name} changed something outside of the pool.")
            if w == 0:
                ran_out += 1
                if unused >= most and spare == enough:
                    sys.exit(f"{name} said that memory ran out, and there was enough.")
            else:
                CALLED.clear()
                if pool.read(gives, w) != what(*xs):
                    sys.exit(f"{name} gave a wrong answer.")
                called += CALLED
            done += 1
    if not 100 < ran_out < done // 2 or min(called[n] for n in HANDED) < 100:
        sys.exit(f"That wasn't a good test: memory ran out {ran_out} times, and the functions to hand over got called this often: {called}.")
    sizes = ", ".join(f"{n} {len(codes['Handed.' + n][1])}" for n in HANDS)
    print(f"{len(HANDS)} functions that get another function ({sizes} bytes): right {done} times {on}, with {len(HANDED)} functions to hand over. "
          f"Memory ran out in {ran_out} of them, and every count was right afterwards.")


# How much new memory the functions below took on the way, at most.
TOOK = [0]


def took(n):
    TOOK[0] += n


def add_to(r, x):
    took(sum_room(r.it, x))
    r.it += x


def bump(r, x):
    old = r.it
    add_to(r, x)
    return old


def tally(r, x, y):
    add_to(r, x)
    return y


def doubles(_, r):
    took(product_room(r.it, 2))
    r.it *= 2


def once(r, x, xs):
    if r.it[:1] == [x]:
        r.it = []
        took(48 + literal("again"))
        return "error", (18, "again")
    r.it = [x] + r.it
    took(CONS + 32)
    return len(xs)


def keep(r, xs):
    took(2 * CONS * (len(xs) + 1))
    r.it = [5] + xs + r.it


def in_core(r, x, _context, _state):
    took(48)
    if x == 0:
        took(136)
        return "error", (0, 0, (0, (0, (3, "not 0"), 1)))
    r.it = [x] + r.it


def in_meta(r, x, *_settings_and_states):
    took(48)
    xs = r.it
    r.it = [x] + xs
    return xs


# Which part of the settings of `MetaM` says that Lean is looking for an instance.
IN_CLASSES = 9


def if_in_classes(r, x, settings, *_more):
    took(48)
    xs = r.it
    r.it = [x] + xs if settings[IN_CLASSES] else xs
    return xs


def act(f, *xs):
    """Call one of those. If it wants several things, it gets a new cell with all of them, and an error comes in one too."""
    CALLED[f[0]] += 1
    took(CONS * len(xs))
    return ACTS[f[0]][1](f[1], *xs)


# Functions to hand over that change a reference: which one they remember, if any, and what they do.
ACTS = {"bump": (NUMBERED, bump), "addTo": (NUMBERED, add_to), "tally": (NUMBERED, tally), "double": (None, doubles), "once": (LISTED, once), "keep": (LISTED, keep), "inCore": (LISTED, in_core), "inMeta": (LISTED, in_meta), "ifInClasses": (LISTED, if_in_classes)}


def between(f, r):
    add_to(r, act(f, 1))
    return act(f, r.it)


def for_each(f, r, xs):
    for x in xs:
        act(f, x)
        add_to(r, x)


def one_then_other(f, g, r):
    act(g, r.it)
    act(f, r.it)
    return r.it


def fold(f, r, xs):
    return functools.reduce(lambda y, x: act(f, y, x), xs, r.it)


def nested_acts(f, r, n):
    """`f`, with a new function around it for each number below `n`. Only the last one gets called."""
    took(96 * n)
    f(r.it)
    for k in reversed(range(n)):
        add_to(r, k)


def set_to(r, x):
    took(number_room(x, words_of(x) + 1))
    r.it = x


def try_both(f, r, x):
    took(64)
    y = act(f, x, r.it)
    if not isinstance(y, tuple):
        return y
    r.it = [x] + r.it
    took(CONS + adds([x], 1))
    return act(f, x + 1, r.it)


def on_each(f, xs, *core):
    took(32)
    for x in xs:
        took(32)
        if e := act(f, x, *core):
            return e
    return 0


def one_after_the_other(a, b, x, *meta):
    took(adds([x], 1) + 64)
    xs = act(a, x, *meta)
    took(CONS * len(xs))
    return xs + act(b, x + 1, *meta)


def in_classes(f, x, settings, *more):
    took(72 + 64)
    return act(f, x, (*settings[:IN_CLASSES], 1, *settings[IN_CLASSES + 1:]), *more)


# What gets one of those, or makes a new one: what it gets, with the name of what fits for each function that it wants, what the answer is, and what it does.
ACTING = {
    "feed": (["bump", NUMBERED], ("plain", "nat"), lambda f, r: act(f, r.it)),
    "between": (["bump", NUMBERED], ("plain", "nat"), between),
    "again": (["double", NUMBERED], ("plain", "nat"), lambda a, r: act(a, r) or act(a, r) or 0),
    "forEach": (["addTo", NUMBERED, NATS], ("plain", "nat"), lambda *xs: for_each(*xs) or 0),
    "oneThenOther": (["keep", "keep", LISTED], ("plain", NATS), one_then_other),
    "tryBoth": (["once", LISTED, "nat"], ("out", IO_ERROR, "nat"), try_both),
    "foldList": (["tally", NUMBERED, NATS], ("plain", "nat"), fold),
    "foldArray": (["tally", NUMBERED, ARRAY], ("plain", "nat"), fold),
    "total": ([NUMBERED, NATS], ("plain", "nat"), lambda r, xs: [(add_to(r, x), add_to(r, x)) for x in xs] and 0 or 0),
    "nested": (["addTo", NUMBERED, "few"], ("plain", "nat"), lambda f, r, n: nested_acts(lambda x: act(f, x), r, n) or 0),
    "nest": ([NUMBERED, "few"], ("plain", "nat"), lambda r, n: nested_acts(lambda x: set_to(r, x + n), r, n) or took(96) or 0),
    "onEach": (["inCore", NATS, *CORE], ("out", EXCEPTION, "nat"), on_each),
    "oneAfterTheOther": (["inMeta", "inMeta", "nat", *META], ("out", EXCEPTION, NATS), one_after_the_other),
    "inClasses": (["ifInClasses", "nat", *META], ("out", EXCEPTION, NATS), in_classes)}


def check_acting(codes, without, call, beside, blocks_memory, now, same_memory, on):
    """The same for functions that get another function that changes a reference. Often it's a reference that they have themselves."""
    done, ran_out, same, called = 0, 0, 0, collections.Counter()
    others = {"Acting." + n: codes["Acting." + n][1] for n in ACTS}
    exactly(codes, {"Acting." + n for n in [*ACTS, *ACTING]}, without, "that get a function with a state")

    def one(k):
        return random.randrange(8) if k == "few" else random.randrange(4) if k == "nat" and random.random() < 0.3 else some([k[0], "nat"] if k == NATS else k)

    for name_, (gets, gives, what) in ACTING.items():
        name = "Acting." + name_
        (least, most), code, block = codes[name]
        kinds = ["action" if k in ACTS else "nat" if k == "few" else k for k in gets]
        for _ in range(400):
            # The code of the new functions that it makes ends at `home`, and the address of that is the last thing that it gets.
            whole, places = beside(name, code + block, others)
            home = [places[name] + len(code) + len(block)] if block else []
            ADDRESSES.clear()
            ADDRESSES.update({n: places["Acting." + n] for n in ACTS})
            asks, enough = least != most, 3584
            spare = random.choice([0, 1264]) if asks and random.random() < 0.05 else enough
            while True:
                xs = [one(k) if k not in ACTS else None for k in gets]
                refs = [(k, x) for k, x in zip(gets, xs) if k in (LISTED, NUMBERED)]
                for i, k in enumerate(gets):
                    if k in ACTS:
                        mine = [x for j, x in refs if j == ACTS[k][0]]
                        xs[i] = k, random.choice(mine) if mine and random.random() < 0.6 else Box(one(ACTS[k][0][1])) if ACTS[k][0] else None
                        refs += [(ACTS[k][0], xs[i][1])] * (xs[i][1] is not None)
                # Often `once` finds the number there already.
                if name_ == "tryBoth" and random.random() < 0.5:
                    xs[0][1].it = [xs[2]] + xs[0][1].it
                known = {"often": random.choice([0, 0.3, 1])}
                words = [build(k, x, known) for k, x in zip(kinds, xs)]
                held = [(k, x) for k, x in [*zip(kinds, xs), *refs] for _ in range(random.randrange(3))]
                theirs = [build(k, x, known) for k, x in held]
                unused = random.choice([0, 16, 48, 8 * random.randrange(60), PLENTY, PLENTY, PLENTY])
                try:
                    pool = Pool(blocks_memory, words + theirs, unused)
                    break
                except MemoryError:
                    pass
            pool.put(BLOCKS + NOTE, spare.to_bytes(8, "little"))
            changes = lambda: [plain(x) if k == "action" or k[0] == "ref" else old for (k, x), old in zip(held, was)]
            before, was = bytes(blocks_memory), [plain(x) for _, x in held]
            w = call(name, max(least, spare) if asks else least, whole, BLOCKS, *map(pool.where, words), *home)[0]
            blocks_memory[:] = now()
            same_memory(name)
            theirs = [pool.where(t) for t in theirs]
            pool.right(name, theirs + [w] * (w != 0))
            if pool.word(BLOCKS + NOTE) != spare:
                sys.exit(f"{name} didn't put the note back the way it was.")
            on_the_way = [changes()]
            Box.wrote = lambda: on_the_way.append(changes())
            TOOK[0] = 0
            CALLED.clear()
            wanted = what(*xs)
            Box.wrote = None
            got = [pool.read(k, t) for t, (k, _) in zip(theirs, held)]
            if got not in (on_the_way if w == 0 else [changes()]):
                sys.exit(f"After {name}, somebody sees the wrong thing.")
            mine = [False] * SIZE
            for a, size in [(BLOCKS, DESK), *pool.tiles]:
                mine[a - BLOCKS:a - BLOCKS + size] = [True] * size
            if any(b != c and not i for b, c, i in zip(before, blocks_memory, mine)):
                sys.exit(f"{name} changed something outside of the pool.")
            if w == 0:
                ran_out += 1
                if unused >= TOOK[0] and spare == enough:
                    sys.exit(f"{name} said that memory ran out, and there was enough.")
            else:
                if pool.read(gives, w) != plain(wanted):
                    sys.exit(f"{name} gave a wrong answer.")
                called += CALLED
            same += len({id(x) for _, x in refs}) < len(refs)
            done += 1
    if not 100 < ran_out < done // 2 or same < 100 or min(called[n] for n in ACTS) < 100:
        sys.exit(f"That wasn't a good test: memory ran out {ran_out} times, {same} times two references were the same one, and the functions to hand over got called this often: {called}.")
    sizes = ", ".join(f"{n} {len(codes['Acting.' + n][1]) + len(codes['Acting.' + n][2])}" for n in ACTING)
    print(f"{len(ACTING)} functions that get or make another function with a state ({sizes} bytes): right {done} times {on}, with {len(ACTS)} functions to hand over, and everybody saw what those wrote. "
          f"Memory ran out in {ran_out} of them, never when there was enough. {same} times two references were the same one.")


def chained(ks):
    return [lambda x, more=sum(ks[i:]): x + more for i in range(len(ks) + 1)]


# Functions that make new ones: what each one gets, what the answer is, what comes out of it, and what the new ones get and give back. With two arguments, the first one makes another new function.
FRESH = {
    "adders": ([NATS], ("list", "new"), lambda ks: [lambda x, k=k: x + k for k in ks], ["nat"], "nat"),
    "scaled": (["bare word", WORDS], ("option", "new"), lambda k, ys: (lambda x: (x * k + ys[0]) % 2**64,) if ys else None, ["word"], "word"),
    "before": ([WORDS], ("option", "new"), lambda xs: (lambda ys: xs + ys,), [WORDS], WORDS),
    "oneOf": (["bare byte", "nat"], ("option", "new"), lambda b, k: (lambda x: x + k if b else x * k,), ["nat"], "nat"),
    "plain": ([NATS], ("list", "new"), lambda xs: [lambda x: x, lambda x: x + 1] if xs else [], ["nat"], "nat"),
    "plus": (["nat"], ("option", "new"), lambda k: (lambda x: lambda y: x + y + k,), ["nat", "nat"], "nat"),
    "chained": ([NATS], ("list", "new"), chained, ["nat"], "nat"),
    "again": (["nat", "nat"], ("option", "new"), lambda k, n: (lambda x: x + k * n,), ["nat"], "nat"),
    "deeper": (["bare word"], ("list", "new"), lambda k: [lambda xs: [2 * x % 2**64 for x in xs], lambda xs: [k] + [2 * x % 2**64 for x in xs]], [WORDS], WORDS),
    "addEach": (["nat", NATS], NATS, lambda x, ks: [x + k for k in ks], [], None),
    "shiftEach": (["bare word", WORDS], WORDS, lambda x, ks: [(x + k) % 2**64 for k in ks], [], None),
    "addToAll": (["nat", NATS], NATS, lambda k, xs: [x + k for x in xs], [], None),
    # Ways to do something, where that's a function and nothing else.
    "hashFrom": (["bare word"], "new", lambda k: lambda x: x ^ k, ["word"], "word"),
    "plusOrTimes": (["bare byte"], "new", lambda b: lambda x: lambda y: x + y if b else x * y, ["nat", "nat"], "nat"),
    "between": ([WORDS], "new", lambda xs: lambda a: lambda b: a + xs + b, [WORDS, WORDS], WORDS),
    # Functions in `IO`. Whoever calls one of those hands over one word more, for the world.
    "actions": (["nat"], ("list", "new"), lambda n: [lambda _: n, lambda _: n + 1, lambda _: ("error", "no")], ["world"], ("or error", "nat")),
    "later": (["nat"], ("option", "new"), lambda k: (lambda x: lambda _: x - k if k <= x else ("error", "no"),), ["nat", "world"], ("or error", "nat")),
    "halfAll": ([NATS], ("or error", NATS), lambda ks: [k // 2 for k in ks] if all(ks) else ("error", "no"), [], None),
    "halfFirst": ([NATS], ("or error", "nat"), lambda ks: next((k // 2 for k in ks if k), ("error", "no")), [], None),
    # With three numbers to remember.
    "threeKept": (["bare word"] * 3, ("option", "new"), lambda a, b, c: (lambda x: (a ^ x) & b | c,), ["word"], "word"),
    # What the functions in `TAKES` want to get.
    "below": (["nat"], ("option", "new"), lambda k: (lambda x: int(x < k),), ["nat"], "answer"),
    "listFirst": (["nat"], ("option", "new"), lambda k: (lambda xs: lambda x: [x + k] + xs,), [NATS, "nat"], NATS),
    "listLast": (["nat"], ("option", "new"), lambda k: (lambda x: lambda xs: [x + k] + xs,), ["nat", NATS], NATS)}


def everywhere(f, t):
    return t and (everywhere(f, t[0]), f(t[1]), everywhere(f, t[2]))


# Functions that get one of those new ones, or all of them, and nobody could write one down for them by hand: who makes them, and then what it gets, what the answer is and what comes out of it.
ONE, ALL = "one of the new ones", "all the new ones"
TAKES = {
    "Handed.maps": ("scaled", [ONE, WORDS], WORDS, lambda f, xs: [f(x) for x in xs]),
    "Handed.everywhere": ("scaled", [ONE, "tree"], "tree", everywhere),
    "Handed.keepIf": ("below", [ONE, NATS], NATS, lambda f, xs: [x for x in xs if f(x)]),
    "Handed.keepIfArray": ("below", [ONE, ARRAY], ARRAY, lambda f, xs: [x for x in xs if f(x)]),
    "Handed.fromLeft": ("listFirst", [ONE, NATS], NATS, lambda f, xs: functools.reduce(lambda ys, x: f(ys)(x), xs, [])),
    "Handed.fromRight": ("listLast", [ONE, NATS], NATS, lambda f, xs: functools.reduce(lambda ys, x: f(x)(ys), xs[::-1], [])),
    "Handed.both": ("listLast", [ONE, "nat", NATS], NATS, lambda f, x, xs: f(x)(f(x)(xs))),
    "Fresh.callEach": ("adders", ["nat", ALL], NATS, lambda x, fs: [f(x) for f in fs]),
    "Fresh.after": ("adders", [ONE, ONE], ("option", "new"), lambda f, g: (lambda x: f(g(x)),)),
    "Fresh.twoOfIt": ("plusOrTimes", [ONE, "bare word"], WORDS, lambda f, x: [x, x])}
# With this much memory it's sure to work.
PLENTY = 4000


def check_fresh(codes, hand_codes, without, call, beside, blocks_memory, now, same_memory, on):
    """The same for functions that make new ones, and then a few calls of those, or a call of a function that gets them. `beside` puts the code of a few functions next to each other, with the code of the new functions that
    each of them makes. It says what to call for each of them, and where the code of its new functions ends."""
    done, calls, taken, ran_out = 0, 0, collections.Counter(), 0
    exactly(codes, {"Fresh.call"} | {"Fresh." + n for n in FRESH} | {n for n in TAKES if n.startswith("Fresh.")}, without, "that make new ones")
    codes = {**codes, **{n: (*c, b"") for n, c in hand_codes.items()}}
    few = lambda: random.choice([0, 1, 2, random.randrange(9)])
    nat = lambda: random.choice([random.randrange(9), random.getrandbits(62), a_nat()])
    some = {"word": anything, "bare word": anything, "nat": nat, "world": lambda: 0, "bare byte": lambda: random.randrange(2), WORDS: lambda: [anything() for _ in range(few())],
            "tree": lambda: tree([anything() for _ in range(few())])}
    some |= {k: lambda: [some["nat"]() for _ in range(few())] for k in (NATS, ARRAY)}
    for name_, taker in [(n, None) for n in FRESH] + [(t[0], n) for n, t in TAKES.items() if n not in without]:
        name = "Fresh." + name_
        gets, gives, what, asks, answer = FRESH[name_]
        if taker:
            _, asks, answer, take = TAKES[taker]
            # These can make many new numbers, so none of them is very big.
            some["nat"] = lambda: random.choice([random.randrange(9), random.getrandbits(62), 2**63 + random.randrange(9)])
        stacks = codes[name][0]
        for _ in range(400):
            places = beside([(n, *codes[n][1:]) for n in (name, "Fresh.call", *([taker] if taker else []))])
            while True:
                xs, ys = [some[k]() for k in gets], [k if k in (ONE, ALL) else some[k]() for k in asks]
                if name_ == "again":
                    xs[1] %= 9
                if name_ in ("halfAll", "halfFirst"):
                    xs[0] = [random.choice([x or 1] * 6 + [0]) for x in xs[0]] if name_ == "halfAll" else [random.choice([x, 0]) for x in xs[0]]
                # For the ones that say if a number is smaller, often a close one.
                if taker and name_ == "below" and ys[1] and random.random() < 0.7:
                    xs[0] = random.choice(ys[1]) + random.randrange(2)
                known = {"often": random.choice([0, 0, 0.3, 1])}
                words = [x if k[:4] == "bare" else build(k, x, known) for k, x in zip(gets, xs)]
                # These are for later, so until then they're ours.
                later = [y if k in (ONE, ALL) or k[:4] == "bare" else build(k, y, known) for k, y in zip(asks, ys)]
                theirs = [(k, x, w) for k, x, w in zip(gets, xs, words) if isinstance(w, Cell) and random.random() < 0.3]
                unused = random.choice([0, 24, 48, 96, 200, PLENTY, PLENTY, PLENTY, PLENTY, PLENTY + 8 * random.randrange(99)])
                try:
                    pool = Pool(blocks_memory, [w for w in words + later if isinstance(w, Cell)] + [w for _, _, w in theirs], unused)
                    break
                except MemoryError:
                    pass
            # Each function that calls another one of these takes 256 boxes of the stack for itself first. Now and then there isn't enough for all of them.
            enough = 3584 if taker or name_ in ("chained", "again", "deeper", "between", "addEach", "shiftEach", "halfAll", "halfFirst") else 1536
            spare = random.choice([1024, 1264, 1280, 2000]) if random.random() < 0.05 else enough
            pool.put(BLOCKS + NOTE, spare.to_bytes(8, "little"))
            theirs = [(k, x, pool.where(c)) for k, x, c in theirs]
            later = [pool.where(c) for c in later]
            n = xs[1] if name_ == "again" else max([len(x) for x in xs if isinstance(x, list)], default=0)

            def do(what_, stack, *args):
                """One call, and a look at everything afterwards."""
                had, before = pool.left(), bytes(blocks_memory)
                code, home = places[what_]
                w = call(what_, max(stack, spare), code, BLOCKS, *args, home)[0]
                blocks_memory[:] = now()
                same_memory(what_)
                if any(pool.read(k, c) != x for k, x, c in theirs):
                    sys.exit(f"{what_} changed a value that isn't its own.")
                if pool.word(BLOCKS + NOTE) != spare:
                    sys.exit(f"{what_} didn't put the note back the way it was.")
                mine = [False] * SIZE
                for a, size in [(BLOCKS, DESK), *pool.tiles]:
                    mine[a - BLOCKS:a - BLOCKS + size] = [True] * size
                if any(b != c and not i for b, c, i in zip(before, blocks_memory, mine)):
                    sys.exit(f"{what_} changed something outside of the pool.")
                if w == 0 and had >= (PLENTY if what_ == name else PLENTY // 2) and spare >= enough:
                    sys.exit(f"{what_} said that memory ran out, and there was enough.")
                return w

            # What's ours the whole time.
            held = [c for _, _, c in theirs]
            cells = lambda: [c for c, k in zip(later, asks) if k not in (ONE, ALL) and k[:4] != "bare"]
            w = do(name, stacks[n], *map(pool.where, words))
            pool.right(name, held + cells() + [w] * (w != 0))
            done += 1
            ran_out += w == 0
            if w == 0 or not asks:
                if w != 0 and pool.read(gives, w) != what(*xs):
                    sys.exit(f"{name} gave a wrong answer.")
                continue

            def look(gives, w, wanted, who):
                """The new functions in an answer: the word for each of them, and what it should do."""
                made = pool.read(gives, w)
                if gives == "new":
                    made, wanted = [made], [wanted]
                if (made is None) != (wanted is None) or made is not None and len(made) != len(wanted):
                    sys.exit(f"{who} gave a wrong answer.")
                return list(zip(made or [], wanted or []))

            def share_(f):
                """Whatever it came in keeps it, so it needs to count us too."""
                if f % 2 == 0:
                    pool.put(f, (pool.word(f, 4) + 1).to_bytes(4, "little"))
                return f

            made = look(gives, w, what(*xs), name)
            if not made and ONE in asks or not made and not taker:
                continue
            held.append(w)
            result = answer
            if taker:
                # Hand over the new ones, and whatever else it gets.
                chosen = [random.choice(made) if k == ONE else (w, [g for _, g in made]) if k == ALL else (c, y) for k, c, y in zip(asks, later, ys)]
                out = do(taker, codes[taker][0][0], *(share_(c) if k in (ONE, ALL) else c for k, (c, _) in zip(asks, chosen)))
                pool.right(taker, held + [out] * (out != 0))
                ran_out += out == 0
                taken[taker] += out != 0
                if out == 0:
                    continue
                wanted = take(*(y for _, y in chosen))
                if taker != "Fresh.after":
                    if pool.read(answer, out) != wanted:
                        sys.exit(f"{taker} gave a wrong answer.")
                    continue
                # This one makes a new one itself.
                (f, g), = look(answer, out, wanted, taker)
                held.append(out)
                result, ys = "nat", [random.randrange(2**62)]
                later = [bare(ys[0])]
            else:
                f, g = random.choice(made)
            share_(f)
            # Call one of the new ones.
            for i, y in enumerate(ys):
                g = g(y)
                f = do("Fresh.call", 0, f, later.pop(0))
                pool.right(taker or name, held + [c for c in later if c % 2 == 0] + [f] * (f != 0))
                calls += 1
                ran_out += f == 0
                if f == 0:
                    break
            if f != 0 and pool.read(result, f) != g:
                sys.exit(f"A function that {taker or name} made gave a wrong answer.")
    few_ = {n: taken[n] for n in TAKES if n not in without and taken[n] < 100}
    if not 300 < ran_out < done or few_:
        sys.exit(f"That wasn't a good test: memory ran out {ran_out} times, and these didn't get enough new functions: {few_}.")
    sizes = ", ".join(f"{n} {len(codes['Fresh.' + n][1]) + len(codes['Fresh.' + n][2])}" for n in FRESH)
    others = ", ".join(f"{n} {len(codes[n][1])}" for n in TAKES if n not in without)
    print(f"{len(FRESH)} functions that make new functions, with the code of those ({sizes} bytes): right {done} times {on}, and {calls} calls of the new ones too. {sum(n not in without for n in TAKES)} functions got one of the new ones "
          f"({others} bytes), and were right {sum(taken.values())} times. Memory ran out in {ran_out} of all these, and every count was right afterwards.")
