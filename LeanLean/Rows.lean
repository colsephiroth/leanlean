import LeanLean.Compile
import LeanLean.X86.Target
import LeanLean.Arm.Target

/-! # Layer 5: comparing strings, as machine code

The functions of `Same.lean`. They are ordinary Lean, and they're compiled like anybody else's, so nothing here has to be trusted. Every function that asks if two strings are the same calls one of these. -/

namespace LeanLean

compile_def equalTextFrom
compile_def equalText
compile_def equalBytesFrom
compile_def equalBytes
compile_def equalTextFrom for arm
compile_def equalText for arm
compile_def equalBytesFrom for arm
compile_def equalBytes for arm

end LeanLean
