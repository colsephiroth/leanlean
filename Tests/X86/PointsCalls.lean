import Tests.X86.Points
import LeanLean.Programs.PointRound
import LeanLean.Programs.Pool.PointText
import LeanLean.Programs.Pool.PointWave
import LeanLean.Compiler.Trusts

/-! Functions on numbers with a decimal point that Lean leaves to C.

Lean says nothing about what comes out of `floor`, `sin` and `toString`. So nobody can prove anything about them either. Here each of them has a function in Lean that does the same, and the claim says in front that it goes by that. -/

namespace Tests.Points
open LeanLean Compile LeanLean.X86

/-! ## With the functions in Lean that are here already -/

compile_def down trusting Float.floor
compile_def up trusting Float.ceil
compile_def nearest trusting Float.round
compile_def downTo trusting Float.floor
compile_def Making.inWords trusting Float.toString
compile_def Making.Place.said trusting Float.toString
compile_def Making.eachDown trusting Float.floor
compile_def Making.farUp
compile_def Making.sine trusting Float.sin
compile_def Making.cosine trusting Float.cos

/-- **Math:** (∀y, ⌊y⌋ by Lean = ⌊y⌋ by us) ⇒ (∀s ∀x, downTo.code comes back from (s, x) with ⌊x / s⌋ · s), on every chip with the usual setting

**English:** if Lean's `floor` gives the largest whole number that isn't above y, as ours does, then the answer is right, down to the last bit. Both conditions are in plain sight: the one about the chip's setting and the one about
`floor`. There's no code in there that nobody has proved. -/
theorem downTo_compiled (real : RealChip) (points : real.Points) (floor_is : ∀ y : Float, y.floor = Point.floor y) (step x : Float) :
    Returns (linuxOn real) downTo.code (step, x) (downTo step x) 48 := downTo.compiled real points floor_is step x

/-- **Math:** x is a number ⇒ floor(x) = ⌊x⌋

**English:** and that ours does is proved. -/
example (x : Float) (h : x.isFinite) : Point.value (Point.floor x) = (Point.value x).floor := Point.floor_value h

/-! Without a number that's calculated by the chip, the claim isn't about a real one. -/

theorem down_compiled (floor_is : ∀ y : Float, y.floor = Point.floor y) (x : Float) : Returns linux down.code x (down x) 32 := down.compiled floor_is x

/--
info: 'Tests.Making.inWords' trusts no other code.
The proof is about calls where this holds:
- `∀ (a : Float), a.toString = Point.text a`: 'Float.toString' is the same as 'Point.text'. Lean leaves the first one to C and says nothing about what comes out of it, so nobody can prove that. The second one is the same in Lean, and that's the code here
- the pool at `desk` is in order, the way `leanCounts` says: everybody else in `others` has what they should
-/
#guard_msgs in
#trusts Making.inWords

/-! Without `trusting`, nothing happens. -/

def halfWave (x : Float) : Float := (x / 2).floor
/--
error: Lean leaves 'Float.floor' to C, and says nothing about what comes out of it. 'LeanLean.Point.floor' is the same in Lean, but nobody can prove that it is.
To use it anyway, say so: compile_def Tests.Points.halfWave trusting Float.floor. Then the claim gets a condition that everyone can see.
-/
#guard_msgs in
compile_def halfWave

def higher (x : Float) : Float := x.ceil
/-- error: 'Tests.Points.higher' doesn't call 'Float.floor', so there's nothing to trust. -/
#guard_msgs in
compile_def higher trusting Float.ceil Float.floor

/-! ## With a function of your own

It doesn't have to be about a `Float`. Lean knows nothing about `spelled`, and `spelledHere` says what it does. -/

end Tests.Points
namespace Tests.Making

opaque spelled (n : UInt64) : String
def spelledHere (n : UInt64) : String := "no. " ++ n.toNat.repr
lean_code spelled := spelledHere

def loud (n : UInt64) : String := spelled n ++ "!"
/--
error: Lean leaves 'Tests.Making.spelled' to C, and says nothing about what comes out of it. 'Tests.Making.spelledHere' is the same in Lean, but nobody can prove that it is.
To use it anyway, say so: compile_def Tests.Making.loud trusting Tests.Making.spelled. Then the claim gets a condition that everyone can see.
-/
#guard_msgs in
compile_def loud
compile_def loud trusting spelled

-- A list with 2⁶⁴ texts in it fits in no computer.
set_option linter.panic false in
/-- It's called from a function that calls itself, and from one that gets called. -/
def countdown : Nat → List String
  | 0 => []
  | n + 1 => spelled n.toUInt64 :: loud n.toUInt64 :: countdown n
compile_def countdown trusting spelled

/-- error: Lean says what 'Tests.Making.spelledHere' does, so you can prove that it's the same as 'Tests.Making.loud'. This is only for functions that Lean leaves to C. -/
#guard_msgs in
lean_code spelledHere := loud
/-- error: There's a function in Lean for 'Tests.Making.spelled' already: 'Tests.Making.spelledHere'. -/
#guard_msgs in
lean_code spelled := spelledHere
opaque spoken (n : UInt64) : String
/--
error: 'Tests.Points.halfWave' has another type than 'Tests.Making.spoken':
  Float → Float
-/
#guard_msgs in
lean_code spoken := Points.halfWave
def aloud (n : UInt64) : String := spoken n
/-- error: 'Tests.Making.aloud' calls 'Tests.Making.spoken' itself. -/
#guard_msgs in
lean_code spoken := aloud

end Tests.Making
namespace Tests.Points
open LeanLean Compile LeanLean.X86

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
/-- error: There's a function in Lean for 'Float.sin' already: 'LeanLean.Point.sin'. -/
#guard_msgs in
c_code Float.sin stack 0 := "double sin(double x) { return x; }"

end Tests.Points
