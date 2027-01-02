import LeanLean.Compiler.Compile
import LeanLean.Runtime.Alloc.PointText

/-! # Layer 5: what Lean leaves to C for a `Float`

`x.floor`, `x.sin` and `toString x` are C in Lean too. Lean says nothing about what comes out of those: they're `opaque`. So nobody can prove anything about them, and a function that uses one has a claim with a condition in front.
`trust_floor`, for example, says that these bytes give what Lean calls `Float.floor`.

Lean's own code asks the C library of the computer that it runs on. Our code can't do that, because its bytes have to be all there is. So the C for it is here. It only uses whole numbers, and no instruction that rounds. So what it
gives doesn't depend on any setting of the chip, and it's the same on x86-64 and on Arm.

- **`floor`, `ceil` and `round`:** there's only one right answer, and every C library gives that.
- **`sin`, `cos`, `exp`, `exp2`, `log`, `log2` and `log10`:** the right answer hardly ever fits in 64 bits. This gives the `Float` that's nearest to it. C libraries promise less, and they don't all agree: for a sine, the one on most Linux
  computers gives the one next to it for about 1 number in 1,000, and for `log10` about 1 in 20. So `x.sin` in an ordinary Lean program can end in another last bit than it does here, and it can also do that from one computer to the next.
- **`toString`:** six digits after the point, like `%f` in C. The number gets written out exactly, up to 309 digits in front of the point, and only the last digit is rounded.

To see what else is C in Lean and has nothing here, like `tan` and `x ^ y`, look at `notYetPoints` in `Read.lean`. Bring some C for them with `c_code`. -/

namespace LeanLean
open Lean Compile

/-- The same C for both kinds of computer. -/
local macro "points_c " f:ident &" stack " n:num " := " c:str : command => `(c_code $f stack $n := $c
c_code $f for arm stack $n := $c)

/-! ## To a whole number

A `Float` has 52 bits after the first one. Those at the end stand for what comes after the point, and the exponent says how many there are. So rounding means taking them away, and adding 1 in front of them if it goes up. -/

/-- `how` is 0 for down, 1 for up, and 2 for the nearest one. -/
def wholeC : String := "
static uint64_t whole(uint64_t v, uint64_t how) {
    int e = (int) (v >> 52 & 2047) - 1023;
    if (e >= 52) return v;
    uint64_t minus = v >> 63;
    if (e < 0) return minus << 63 | ((how == 2 ? e == -1 : v << 1 && minus != how) ? 0x3ff0000000000000 : 0);
    uint64_t rest = 0xfffffffffffff >> e;
    if (!(v & rest)) return v;
    if (how == 2) v += 0x8000000000000 >> e; else if (minus != how) v += rest;
    return v & ~rest;
}
"
local macro "whole_c " f:ident " := " c:str : command => do
  let all := Lean.Syntax.mkStrLit (wholeC ++ c.getString)
  `(points_c $f stack 128 := $all)

whole_c Float.floor := "double floor(double x) { return __builtin_bit_cast(double, whole(__builtin_bit_cast(uint64_t, x), 0)); }"
whole_c Float.ceil := "double ceil(double x) { return __builtin_bit_cast(double, whole(__builtin_bit_cast(uint64_t, x), 1)); }"
whole_c Float.round := "double round(double x) { return __builtin_bit_cast(double, whole(__builtin_bit_cast(uint64_t, x), 2)); }"

/-! ## Numbers between 0 and 1

What comes next calculates with `part`s: 192 bits after the point, in three words. That's far more than a `Float` has, so it's enough to round once, at the end. -/

def partC : String := "
typedef unsigned __int128 two;
typedef struct { uint64_t w[3]; } part;

static part times(part a, part b) {
    uint64_t t[6] = {0};
    for (int i = 2; i >= 0; i--) {
        uint64_t up = 0;
        for (int k = 2; k >= 0; k--) { two s = (two) a.w[i] * b.w[k] + t[i + k + 1] + up; t[i + k + 1] = s; up = s >> 64; }
        t[i] = up;
    }
    return (part) {{t[0], t[1], t[2]}};
}
static part over(part a, uint64_t n) {
    uint64_t rest = 0;
    for (int i = 0; i < 3; i++) {
        uint64_t high = rest << 32 | a.w[i] >> 32;
        uint64_t low = high % n << 32 | (uint32_t) a.w[i];
        a.w[i] = high / n << 32 | low / n;
        rest = low % n;
    }
    return a;
}
static part plus(part a, part b) {
    uint64_t up = 0;
    for (int i = 2; i >= 0; i--) { two s = (two) a.w[i] + b.w[i] + up; a.w[i] = s; up = s >> 64; }
    return a;
}
static part opposite(part a) { return plus((part) {{~a.w[0], ~a.w[1], ~a.w[2]}}, (part) {{0, 0, 1}}); }
"

/-- The end of most of them. -/
def roundedC : String := "
// The number of 53 bits that's nearest to a · 2^(e - 1022). None of these numbers is right in the middle between two.
static uint64_t rounded(part a, int e, uint64_t minus) {
    while (!(a.w[0] >> 63)) { a = plus(a, a); e--; }
    return (minus << 63 | (uint64_t) e << 52) + (a.w[0] >> 11 & 0xfffffffffffff) + (a.w[0] >> 10 & 1);
}
"

/-! ## Sine and cosine

First, how many quarters of a turn is it? That's x · 2/π. For a large x, only the digits of 2/π far behind the point matter, because 4 quarters are a whole turn. So there's a table of 1,344 bits of it, and `wave` takes the 320 that
count. What's left over is at most half a quarter, an angle of up to π/4. The sine of that is a - a³/6 + a⁵/120 - …, and the cosine is 1 - a²/2 + a⁴/24 - …. All of this has 192 bits after the point, and only the end gets rounded. -/

/-- The sine, and a quarter of a turn `ahead` of that it's the cosine. -/
def waveC : String := partC ++ roundedC ++ "
static uint64_t wave(uint64_t v, uint64_t ahead) {
    static const uint64_t quarters[21] = {
        0xa2f9836e4e441529, 0xfc2757d1f534ddc0, 0xdb6295993c439041, 0xfe5163abdebbc561, 0xb7246e3a424dd2e0,
        0x06492eea09d1921c, 0xfe1deb1cb129a73e, 0xe88235f52ebb4484, 0xe99c7026b45f7e41, 0x3991d639835339f4,
        0x9c845f8bbdf9283b, 0x1ff897ffde05980f, 0xef2f118b5a0a6d1f, 0x6d367ecf27cb09b7, 0x4f463f669e5fea2d,
        0x7527bac7ebe5f17b, 0x3d0739f78a5292ea, 0x6bfb5fb11f8d5d08, 0x56033046fc7b6bab, 0xf0cfbc209af4361d,
        0xa9e391615ee61b08};
    static const part more = {{0x921fb54442d18469, 0x898cc51701b839a2, 0x52049c1114cf98e8}};
    uint64_t minus = ahead ? 0 : v >> 63;
    int e = v >> 52 & 2047;
    if (e == 2047) return 0x7ff8000000000000;
    if (e < 1023 - 27) return ahead ? 0x3ff0000000000000 : v;
    uint64_t m = (v & 0xfffffffffffff) | 0x10000000000000;
    e -= 1075;
    int skip = e > 2 ? e - 2 : 0;
    uint64_t p[7] = {0}, up = 0;
    for (int i = 4; i >= 0; i--) {
        uint64_t q = quarters[skip / 64 + i];
        if (skip % 64) q = q << skip % 64 | quarters[skip / 64 + i + 1] >> (64 - skip % 64);
        two s = (two) q * m + up;
        p[i + 1] = s; up = s >> 64;
    }
    p[0] = up;
    for (int k = 2 - (e - skip); k > 0; k -= 32) {
        int by = k < 32 ? k : 32;
        for (int i = 5; i > 0; i--) p[i] = p[i] >> by | p[i - 1] << (64 - by);
        p[0] >>= by;
    }
    uint64_t turn = (p[1] >> 62) + ahead;
    part f;
    for (int i = 0; i < 3; i++) f.w[i] = p[i + 1] << 2 | p[i + 2] >> 62;
    if (f.w[0] >> 63) { turn++; f = opposite(f); if (!(turn & 1)) minus ^= 1; }
    minus ^= turn >> 1 & 1;
    f = plus(f, times(f, more));
    part square = times(f, f);
    part term = turn & 1 ? over(square, 2) : f, sum = term;
    for (uint64_t n = turn & 1 ? 3 : 2; term.w[0] | term.w[1] | term.w[2]; n += 2) {
        term = over(times(term, square), n * (n + 1));
        sum = plus(sum, n & 2 ? opposite(term) : term);
    }
    if (turn & 1) sum = opposite(sum);
    e = 1022;
    if (turn & 1 && !(sum.w[0] | sum.w[1] | sum.w[2])) return minus << 63 | 0x3ff0000000000000;
    return rounded(sum, e, minus);
}
"
local macro "wave_c " f:ident " := " c:str : command => do
  let all := Lean.Syntax.mkStrLit (waveC ++ c.getString)
  `(points_c $f stack 640 := $all)

wave_c Float.sin := "double sin(double x) { return __builtin_bit_cast(double, wave(__builtin_bit_cast(uint64_t, x), 0)); }"
wave_c Float.cos := "double cos(double x) { return __builtin_bit_cast(double, wave(__builtin_bit_cast(uint64_t, x), 1)); }"

/-! ## Powers and logarithms

Both go through powers of 2. For `exp`, eˣ is 2^(x · log₂ e). The whole part of that is the exponent of the answer. For what's behind the point, f, 2ᶠ is 1 + g + g²/2 + g³/6 + … with g = f · ln 2. For `log2`, x is 2ᵏ · z with a z between √½ and √2,
and ln z is 2 · (s + s³/3 + s⁵/5 + …) with s = (z - 1) / (z + 1). The other logarithms are that one times ln 2 or times log₁₀ 2. -/

def powerC : String := partC ++ "
static uint64_t some(part a) { return a.w[0] | a.w[1] | a.w[2]; }
// The number of times n + a, where n goes up too.
static uint64_t scaled(uint64_t n, part *a, part by) {
    uint64_t up = 0;
    *a = times(*a, by);
    for (int i = 2; i >= 0; i--) { two s = (two) by.w[i] * n + a->w[i] + up; a->w[i] = s; up = s >> 64; }
    return up;
}
#define doubling (part) {{0xb17217f7d1cf79ab, 0xc9e3b39803f2f6af, 0x40f343267298b62d}}
#define back (part) {{0x71547652b82fe177, 0x7d0ffda0d23a7d11, 0xd6aef551bad2b4b1}}
#define tenth (part) {{0x4d104d427de7fbcc, 0x47c4acd605be48bc, 0x13569862a1e8f9a4}}
#define none (part) {{0, 0, 0}}
"

/-- How many doublings it takes from 1 to x, times `by`. With 0 for `by` it's just how many. -/
def doublingsC : String := powerC ++ roundedC ++ "
static uint64_t doublings(uint64_t v, part by) {
    if (!(v << 1)) return 0xfff0000000000000;
    if (v > 0x7ff0000000000000) return 0x7ff8000000000000;
    if (v == 0x7ff0000000000000) return v;
    int k = (int) (v >> 52) - 1023;
    uint64_t m = v & 0xfffffffffffff;
    if (k > -1023) m |= 0x10000000000000; else for (k++; !(m >> 52); k--) m += m;
    uint64_t one = 0x10000000000000;
    if (m > 0x16a09e667f3bcc) { one += one; k++; }
    uint64_t less = m < one, rest = less ? one - m : m - one;
    part s = none;
    for (int i = 0; i < 192; i++) {
        uint64_t fits = (rest += rest) >= m + one;
        s.w[i / 64] = s.w[i / 64] << 1 | fits;
        if (fits) rest -= m + one;
    }
    part square = times(s, s), sum = s;
    for (uint64_t n = 3; some(s); n += 2) { s = times(s, square); sum = plus(sum, over(s, n)); }
    sum = plus(sum, times(sum, back));
    sum = plus(sum, sum);
    uint64_t minus = k < 0 || (!k && less), n = k < 0 ? -k : k;
    if (n && minus != less && some(sum)) { n--; sum = opposite(sum); }
    if (some(by)) n = scaled(n, &sum, by);
    if (!n && !some(sum)) return 0;
    int e = 1022;
    for (; n; n >>= 1) {
        for (int i = 2; i > 0; i--) sum.w[i] = sum.w[i] >> 1 | sum.w[i - 1] << 63;
        sum.w[0] = sum.w[0] >> 1 | n << 63;
        e++;
    }
    return rounded(sum, e, minus);
}
"
local macro "log_c " f:ident " := " c:str : command => do
  let all := Lean.Syntax.mkStrLit (doublingsC ++ c.getString)
  `(points_c $f stack 640 := $all)

log_c Float.log2 := "double log2(double x) { return __builtin_bit_cast(double, doublings(__builtin_bit_cast(uint64_t, x), none)); }"
log_c Float.log := "double log(double x) { return __builtin_bit_cast(double, doublings(__builtin_bit_cast(uint64_t, x), doubling)); }"
log_c Float.log10 := "double log10(double x) { return __builtin_bit_cast(double, doublings(__builtin_bit_cast(uint64_t, x), tenth)); }"

/-- 1, doubled x · (1 + `by`) times. -/
def doubledC : String := powerC ++ "
static uint64_t doubled(uint64_t v, part by) {
    uint64_t minus = v >> 63, m = v & 0xfffffffffffff;
    int e = v >> 52 & 2047;
    if (e == 2047 && m) return 0x7ff8000000000000;
    if (e > 1033) return minus ? 0 : 0x7ff0000000000000;
    if (e < 959) return 0x3ff0000000000000;
    m |= 0x10000000000000;
    part f = none;
    uint64_t n = m + scaled(m, &f, by);
    for (int k = 1075 - e; k > 0; k -= 32) {
        int by = k < 32 ? k : 32;
        for (int i = 2; i > 0; i--) f.w[i] = f.w[i] >> by | f.w[i - 1] << (64 - by);
        f.w[0] = f.w[0] >> by | n << (64 - by);
        n >>= by;
    }
    int k = n;
    if (minus) { k = -k; if (some(f)) { k--; f = opposite(f); } }
    if (k > 1023) return 0x7ff0000000000000;
    if (k < -1075 || (k == -1075 && !some(f))) return 0;
    f = times(f, doubling);
    part term = f, sum = f;
    for (uint64_t n = 2; some(term); n++) { term = over(times(term, f), n); sum = plus(sum, term); }
    if (k > -1023) return ((uint64_t) (k + 1023) << 52) + (sum.w[0] >> 12) + (sum.w[0] >> 11 & 1);
    uint64_t last = (0x8000000000000000 | sum.w[0] >> 1) >> (-k - 1012);
    return (last >> 1) + (last & 1);
}
"
local macro "exp_c " f:ident " := " c:str : command => do
  let all := Lean.Syntax.mkStrLit (doubledC ++ c.getString)
  `(points_c $f stack 640 := $all)

exp_c Float.exp2 := "double exp2(double x) { return __builtin_bit_cast(double, doubled(__builtin_bit_cast(uint64_t, x), none)); }"
exp_c Float.exp := "double exp(double x) { return __builtin_bit_cast(double, doubled(__builtin_bit_cast(uint64_t, x), back)); }"

/-! ## The letters of a number

A million times the number is a whole one, but for the part that gets rounded. That has up to 1,044 bits, and its digits come out from the last one on. Each letter starts from nothing, because the C keeps nothing between two calls. For
most numbers that's quick. One of 300 digits takes a few milliseconds. -/

points_c Point.letterOf stack 768 := "
static uint64_t written(uint64_t v, uint8_t t[320]) {
    uint64_t m = v & 0xfffffffffffff;
    int e = v >> 52 & 2047, at = 320;
    if (e == 2047) {
        const uint32_t word = m ? 0x4e614e : 0x696e66;
        for (int i = 0; i < 3; i++) t[--at] = word >> 8 * i;
        if (!m && v >> 63) t[--at] = 45;
        return 320 - at;
    }
    if (e) m |= 0x10000000000000; else e = 1;
    e -= 1075;
    // A million times the number, rounded to a whole one. If it's right in the middle, that's the even one.
    unsigned __int128 all = (unsigned __int128) m * 1000000;
    if (e < 0) {
        if (e < -127) all = 0;
        else {
            unsigned __int128 half = (unsigned __int128) 1 << (-e - 1), rest = all & (2 * half - 1);
            all = all >> (-e - 1) >> 1;
            if (rest > half || (rest == half && (all & 1))) all++;
        }
        e = 0;
    }
    uint32_t n[36];
    for (int i = 0; i < 36; i++) n[i] = 0;
    for (int i = 0; i < 4; i++) {
        uint64_t part = (uint64_t) (uint32_t) (all >> 32 * i) << e % 32;
        n[e / 32 + i] |= part;
        n[e / 32 + i + 1] = part >> 32;
    }
    int top = e / 32 + 4;
    for (int left = 7; left > 0 || top >= 0; left--) {
        uint64_t digit = 0;
        for (int i = top; i >= 0; i--) { digit = digit << 32 | n[i]; n[i] = digit / 10; digit %= 10; }
        t[--at] = 48 + digit;
        if (left == 2) t[--at] = 46;
        while (top >= 0 && !n[top]) top--;
    }
    if (v >> 63) t[--at] = 45;
    return 320 - at;
}
uint32_t letterOf(double x, uint64_t k) {
    uint8_t t[320];
    uint64_t n = written(__builtin_bit_cast(uint64_t, x), t);
    return k < n ? t[320 - n + k] : 0xffffffff;
}"

end LeanLean
