import LeanLean.Compiler.Compile
import LeanLean.Machine.X86.Target
import LeanLean.Machine.Arm.Target

/-! # Layer 5: comparing strings and reading a letter, as machine code

The functions of `Runtime/Core/Same.lean` and `Runtime/Core/Letters.lean`. They are ordinary Lean, and they're compiled like anybody else's, so nothing here has to be trusted. Every function that asks if two strings are the same calls one of these, and so does every one that asks for a letter. -/

namespace LeanLean

compile_def equalTextFrom
compile_def equalText
compile_def equalBytesFrom
compile_def equalBytes
compile_def sixMore
compile_def letterAt
compile_def isLetterAt
compile_def equalTextFrom for arm
compile_def equalText for arm
compile_def equalBytesFrom for arm
compile_def equalBytes for arm
compile_def sixMore for arm
compile_def letterAt for arm
compile_def isLetterAt for arm

end LeanLean
