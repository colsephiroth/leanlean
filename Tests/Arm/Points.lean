import Tests.Points
import LeanLean.Programs.Points
import LeanLean.Programs.Pool.PointTextArm
import LeanLean.Programs.Pool.LogArm
import LeanLean.Compiler.Making
import LeanLean.Programs.Pool.Arm

/-! Functions from `Tests/Points.lean` as Arm machine code: the ones that only look at the bits, or leave the rest to C. There's no description yet of how an Arm chip calculates with numbers with a decimal point. -/

namespace Tests.Points
open LeanLean Compile

compile_def opposite for arm
compile_def size for arm
compile_def noneOr for arm
compile_def isNone for arm
compile_def isPlain for arm
compile_def isEndless for arm
compile_def isEqual for arm
compile_def bitsOf for arm
compile_def withBits for arm
compile_def whole for arm
compile_def thirtyTwo for arm
compile_def sixteen for arm
compile_def byte for arm
compile_def Making.ifNumber for arm
compile_def Making.sizeInBits for arm

/-! C works here too, also if it calculates with such numbers itself. What it does is a condition of the claim. This is the same C as in `Tests/X86/PointsCalls.lean`. -/

compile_def down for arm trusting Float.floor
compile_def up for arm trusting Float.ceil
compile_def nearest for arm trusting Float.round
compile_def sine for arm trusting Float.sin
compile_def cosine for arm trusting Float.cos
compile_def inTwos for arm trusting Float.log2
compile_def inEs for arm trusting Float.log
compile_def inTens for arm trusting Float.log10
compile_def doubled for arm trusting Float.exp2
compile_def grown for arm trusting Float.exp
compile_def Making.inWords for arm trusting Point.letterOf
compile_def Making.Place.said for arm trusting Point.letterOf
compile_def Making.eachDown for arm trusting Float.floor

c_code wave for arm stack 128 := "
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
compile_def waveTwice for arm trusting wave

/-- **Math:** (∀x, wave.arm.code comes back from x with wave(x)) ⇒ (∀x, waveTwice.arm.code comes back from x with wave(wave(x))) -/
theorem waveTwice_compiled (real : Arm.RealChip) (trust_wave : ∀ x, Returns (Arm.bareOn real) wave.arm.code x (wave x) 128) (x : Float) :
    Returns (Arm.bareOn real) waveTwice.arm.code x (waveTwice x) 160 := waveTwice.arm.compiled real trust_wave x

/-- error: So far I can't calculate with numbers with a decimal point on Arm. -/
#guard_msgs in
compile_def sum for arm
/-- error: So far I can't calculate with numbers with a decimal point on Arm. -/
#guard_msgs in
compile_def ofByte for arm

end Tests.Points
