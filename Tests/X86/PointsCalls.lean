import Tests.X86.Points
import LeanLean.Programs.Pool.PointText
import LeanLean.Compiler.Trusts

/-! Functions on numbers with a decimal point that call C.

Lean's own `floor`, `sin` and `toString` are C, and Lean says nothing about what comes out of them. So nobody can prove anything about them either. What the C should do stands in the claim. -/

namespace Tests.Points
open LeanLean Compile LeanLean.X86

/-! ## With the C that's here already -/

compile_def down trusting Float.floor
compile_def up trusting Float.ceil
compile_def nearest trusting Float.round
compile_def sine trusting Float.sin
compile_def cosine trusting Float.cos
compile_def inTwos trusting Float.log2
compile_def inEs trusting Float.log
compile_def inTens trusting Float.log10
compile_def doubled trusting Float.exp2
compile_def grown trusting Float.exp
compile_def downTo trusting Float.floor
/-- One letter of a number that's written out. `Tests/X86/NativePoints.lean` puts them together. -/
def letterIn (x : Float) (k : UInt64) : UInt64 := (Point.letterOf x k.toNat).toUInt64
compile_def letterIn trusting Point.letterOf
compile_def Making.inWords trusting Point.letterOf
compile_def Making.Place.said trusting Point.letterOf
compile_def Making.eachDown trusting Float.floor

/-- **Math:** (∀y, Float.floor.code comes back from y with ⌊y⌋) ⇒ (∀s ∀x, downTo.code comes back from (s, x) with ⌊x / s⌋ · s), on every chip with the usual setting

**English:** if the C gives the whole number below that Lean means, then the rest is right, down to the last bit. Both conditions are in plain sight: the one about the chip's setting and the one about the C. -/
theorem downTo_compiled (real : RealChip) (points : real.Points) (trust_floor : ∀ y : Float, Returns (linuxOn real) Float.floor.code y y.floor 128) (step x : Float) :
    Returns (linuxOn real) downTo.code (step, x) (downTo step x) 160 := downTo.compiled real points trust_floor step x

/--
info: 'Tests.Making.inWords' trusts this code to do what it should, without a proof: LeanLean.Point.letterOf
The proof is about calls where this holds:
- the pool at `desk` is in order, the way `leanCounts` says: everybody else in `others` has what they should
-/
#guard_msgs in
#trusts Making.inWords

/-! Without `trusting`, nothing happens. -/

def halfWave (x : Float) : Float := (x / 2).sin
/--
error: 'Float.sin' is C, and nobody has proved what it does.
To use it anyway, say so: compile_def Tests.Points.halfWave trusting Float.sin. Then the claim gets a condition that everyone can see.
-/
#guard_msgs in
compile_def halfWave

/-! ## With C of your own

It gets and gives a `double`. The numbers and the two tables that it reads come along: they're a part of `wave.code`, right behind the instructions. -/

c_code wave stack 128 := "
  double wave(double x) {
    static const double odd[8] = {-0.16666666666666666, 0.008333333333333333, -0.0001984126984126984, 2.7557319223985893e-06, -2.505210838544172e-08, 1.6059043836821613e-10, -7.647163731819816e-13, 2.8114572543455206e-15};
    static const double even[8] = {-0.5, 0.041666666666666664, -0.001388888888888889, 2.48015873015873e-05, -2.755731922398589e-07, 2.08767569878681e-09, -1.1470745597729725e-11, 4.779477332387385e-14};
    if (!(__builtin_fabs(x) < 1e6)) return x - x;
    // How many quarters of a turn? Take those away. π / 2 comes in three parts, and the first two have zeros at the end, so that nothing gets rounded in `n * …`.
    long n = x * 0.6366197723675814 + (x < 0 ? -0.5 : 0.5);
    double r = x - n * 1.5707963267341256 - n * 6.077100506303966e-11 - n * 2.0222662487959506e-21;
    const double* t = n & 1 ? even : odd;
    double sum = 0;
    for (int i = 7; i >= 0; i--) sum = sum * (r * r) + t[i];
    sum = n & 1 ? 1 + r * r * sum : r + r * r * r * sum;
    return n & 2 ? -sum : sum;
  }"

compile_def above trusting wave
compile_def waveTwice trusting wave

/-- **Math:** (∀x, wave.code comes back from x with wave(x)) ⇒ (∀m, above.code comes back from m with ½ - ½ · wave(m · 0.10471975511965977)), on every chip with the usual setting -/
theorem above_compiled (real : RealChip) (points : real.Points) (trust_wave : ∀ x, Returns (linuxOn real) wave.code x (wave x) 128) (minutes : Float) :
    Returns (linuxOn real) above.code minutes (above minutes) 160 := above.compiled real points trust_wave minutes

/-! Nobody checks what the C does. This one is wrong nearly everywhere. Then the condition is false, and the claim says nothing. Nobody notices that but whoever reads the C. -/

@[noinline] opaque other (x : Float) : Float
c_code other stack 0 := "double other(double x) { return x - x * x * x / 6; }"
def others (x : Float) : Float := other x
compile_def others trusting other

/-! Two numbers can come in a structure, and a `-` in C makes the compiler read 16 boxes at once from behind the code. Those may only begin at certain places, so `c_code` lets it read them another way. -/

@[noinline] opaque turned (x y : Float) : Float
c_code turned stack 0 := "struct place { double x, y; }; double turned(struct place p) { return -p.x + p.y; }"
def turnedTwice (x y : Float) : Float := turned (turned x y) x
compile_def turnedTwice trusting turned

/-! ## What the C has to look like -/

@[noinline] opaque more (x : Float) : Float
/-- error: 'more' gets a 'float'. So far C can only get whole numbers of up to 64 bits, doubles, addresses and structures of those. -/
#guard_msgs in
c_code more stack 0 := "double more(float x) { return x; }"
/-- error: 'more' answers with a 'unsigned long', and the function in Lean answers with a Float. In C that's a double. -/
#guard_msgs in
c_code more stack 0 := "uint64_t more(double x) { return x; }"
/-- error: It uses something that isn't in here, like another function or a variable of its own. So these bytes alone can't do what it does. -/
#guard_msgs in
c_code more stack 0 := "double cos(double); double more(double x) { return cos(x); }"
/-- error: It has memory of its own (.data). Nobody hands that over in a call, so the condition would be false. -/
#guard_msgs in
c_code more stack 0 := "static double last = 1; double more(double x) { return last += x; }"
/-- error: 'Float.sin' has machine code already. -/
#guard_msgs in
c_code Float.sin stack 0 := "double sin(double x) { return x; }"

end Tests.Points
