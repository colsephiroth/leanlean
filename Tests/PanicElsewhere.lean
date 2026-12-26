/-! Functions for `Panic.lean`, in a file that doesn't import LeanLean. So nobody got a warning here. -/

namespace Tests.Elsewhere

def pick (xs : Array UInt64) (i : Nat) : UInt64 := xs[i]!
def pickTwice (xs : Array UInt64) (i : Nat) : UInt64 := pick xs i + pick xs (i + 1)
def fine (xs : Array UInt64) (i : Nat) : UInt64 := xs.getD i 0

end Tests.Elsewhere
