import Tests.Many
import LeanLean.Compiler.Compile

/-! Functions from `Tests/Many.lean` as Arm machine code. -/

namespace Tests.Many

compile_def weighSeven for arm
compile_def weighNine for arm
compile_def weighMost for arm
-- Lean stops looking for the way to hand something over after 128 steps.
set_option synthInstance.maxSize 1000 in
compile_def lastOfMany for arm
compile_def handsOn for arm
compile_def goRound for arm
compile_def mostStay for arm
compile_def goesDown for arm
compile_def busy for arm
compile_def mixed for arm
compile_def remembers for arm
compile_def remembersSome for arm
compile_def fourBytes for arm
c_code inC for arm stack 0 := "
  struct two { uint64_t a, b; };
  uint64_t inC(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, struct two fg, uint64_t h, struct two ij) {
    return (a + 3 * b + 5 * c + 7 * d + 11 * e + 13 * fg.a + 17 * fg.b) ^ (h * ij.a - ij.b);
  }"
compile_def usesC for arm trusting inC

end Tests.Many
