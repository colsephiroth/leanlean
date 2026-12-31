import Tests.Many
import LeanLean.Compiler.Compile

/-! Functions from `Tests/Many.lean` as x86-64 machine code. -/

namespace Tests.Many

compile_def weighSeven
compile_def weighNine
compile_def weighMost
-- Lean stops looking for the way to hand something over after 128 steps.
set_option synthInstance.maxSize 1000 in
compile_def lastOfMany
compile_def handsOn
compile_def goRound
compile_def mostStay
compile_def goesDown
compile_def busy
compile_def mixed
compile_def remembers
compile_def remembersSome
compile_def fourBytes
c_code inC stack 0 := "
  struct two { uint64_t a, b; };
  uint64_t inC(uint64_t a, uint64_t b, uint64_t c, uint64_t d, uint64_t e, struct two fg, uint64_t h, struct two ij) {
    return (a + 3 * b + 5 * c + 7 * d + 11 * e + 13 * fg.a + 17 * fg.b) ^ (h * ij.a - ij.b);
  }"
compile_def usesC trusting inC

end Tests.Many
