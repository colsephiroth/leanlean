import LeanLean.Lint.Named
import LeanLean.Machine.Buf

/-! Loops that count in bigger steps, like `for i in [0:n:2]`: over numbers and blocks, in functions that make values, and in ones that work with references. `Tests/X86/Steps.lean` and `Tests/Arm/Steps.lean` compile them.

Lean only finds the proof that a step isn't 0 by itself if the step is written out. For any other one, the range gets that proof from whoever calls the function. -/

namespace Tests
open LeanLean

/-- **Math:** 0 + 2 + 4 + … mod 2⁶⁴, with every even number below n -/
def everyOther (n : Nat) : UInt64 := Id.run do
  let mut sum := 0
  for i in [0:n:2] do sum := sum.wrappingAdd (.ofNatWrapping i)
  return sum

/-- **Math:** a + (a + s) + (a + 2s) + … mod 2⁶⁴, with every number below n

**English:** all three are arguments. The next number after the last one may not fit in a register any more, so the loop can't just add `s` and look. -/
def sumInSteps (a n s : Nat) (pos : 0 < s) : UInt64 := Id.run do
  let mut sum := 0
  for i in (⟨a, n, s, pos⟩ : Std.Legacy.Range) do sum := sum.wrappingAdd (.ofNatWrapping i)
  return sum

/-- **Math:** ⌈n / s⌉

**English:** how many turns the loop has. -/
def howManySteps (n s : Nat) (pos : 0 < s) : UInt64 := Id.run do
  let mut count := 0
  for _ in (⟨0, n, s, pos⟩ : Std.Legacy.Range) do count := count.wrappingAdd 1
  return count

/-- Every third byte, from the second one on. Here `h` says that `i` is in range, so `b[i]` needs no question. -/
def everyThird (b : @& Buf) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for h : i in [1:b.size:3] do sum := sum.wrappingAdd b[i].toUInt64
  return sum

/-- The same with a step that's an argument. -/
def everySoMany (b : @& Buf) (s : Nat) (pos : 0 < s) : UInt64 := Id.run do
  let mut sum : UInt64 := 0
  for h : i in (⟨0, b.size, s, pos⟩ : Std.Legacy.Range) do sum := sum.wrappingAdd b[i].toUInt64
  return sum

namespace Making

/-- The even numbers below `n`, the largest one first. -/
def evens (n : Nat) : List Nat := Id.run do
  let mut out := []
  for i in [0:n:2] do out := i :: out
  return out

def evensInRow (n : Nat) : Array Nat := Id.run do
  let mut ys := #[]
  for i in [0:n:2] do ys := ys.push i
  return ys

/-- All three can be any size, also too big for a register. -/
def inSteps (a n s : Nat) (pos : 0 < s) : Array Nat := Id.run do
  let mut ys := #[]
  for i in (⟨a, n, s, pos⟩ : Std.Legacy.Range) do ys := ys.push i
  return ys

/-- Every third thing. `xs[i]` needs no question here either. -/
def eachThird (xs : Array Nat) : Array Nat := Id.run do
  let mut ys := #[]
  for h : i in [0:xs.size:3] do ys := ys.push xs[i]
  return ys

/-- With a step that's an argument. The proof that `xs[i]` is there also speaks of the one that the step isn't 0. If it gets to a 0, it stops. -/
def eachSoMany (xs : Array Nat) (s : Nat) (pos : 0 < s) : Array Nat := Id.run do
  let mut ys := #[]
  for h : i in (⟨0, xs.size, s, pos⟩ : Std.Legacy.Range) do
    if xs[i] = 0 then break
    ys := ys.push xs[i]
  return ys

end Making

namespace Refs

/-- Each turn writes. -/
def pushEvens (r : IO.Ref (List Nat)) (xs : List Nat) : BaseIO Unit := do
  for i in [0:xs.length:2] do r.modify (i :: ·)

/-- The same by one. -/
def pushEach (r : IO.Ref (List Nat)) (xs : List Nat) : BaseIO Unit := do
  for i in [0:xs.length] do r.modify (i :: ·)

/-- In `IO`, a loop can't know yet that `i` is in the range. So it asks, and that's what the compiler suggests too. -/
def pushItems (r : IO.Ref (List Nat)) (xs : Array Nat) : BaseIO Unit := do
  for i in [0:xs.size] do if _ : i < xs.size then r.modify (xs[i] :: ·)

/-- The step is `k + 1`, so it's never 0. -/
def pushSteps (r : IO.Ref (List Nat)) (xs : List Nat) (k : Nat) : BaseIO Unit := do
  for i in (⟨0, xs.length, k + 1, Nat.succ_pos k⟩ : Std.Legacy.Range) do r.modify (i :: ·)

end Refs
end Tests
