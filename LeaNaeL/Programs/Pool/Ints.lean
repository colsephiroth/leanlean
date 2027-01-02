import LeaNaeL.Programs.Pool.Code

/-! # Layer 5: reading and making `Int`s of any size, as machine code

The functions of `Runtime/Alloc/BigInt.lean`, for Lean's own way to lay out values. Every function that takes, compares or makes an `Int` calls these. -/

namespace LeaNaeL

compile_int_pool leanCounts

end LeaNaeL
