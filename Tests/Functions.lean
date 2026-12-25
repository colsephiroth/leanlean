import Leanlean

/-! The page's functions, as normal Lean functions with normal proofs. -/

namespace Tests
open Leanlean

def good (b : Buf) (h : 0 < b.size) : Buf := b.set 0 7

/-- This should be refused, because there's only one block. It builds, because the use-it-once check doesn't exist yet. -/
def bad (b : Buf) (h : 0 < b.size) : Buf × Buf := (b.set 0 7, b)

/-- Math: good(b) = b[0 ↦ 7] -/
theorem good_items (b : Buf) (h : 0 < b.size) : (good b h).items.out = b.items.out.set 0 7 := Buf.items_set b 0 7 h

/-- The first item is 7, and the others are what they were. -/
theorem good_first (b : Buf) (h : 0 < b.size) : (good b h).items.out[0] = 7 := by
  simp only [good, Buf.getElem_items_set]; rfl
theorem good_others (b : Buf) (h : 0 < b.size) (i : Nat) (hi : i < b.size) (ne : i ≠ 0) :
    (good b h).items.out[i] = b.items.out[i] := by
  simp only [good, Buf.getElem_items_set, Ne.symm ne]; rfl

@[grind] def double (x : UInt64) : UInt64 := x + x
theorem double_eq (x : UInt64) : double x = 2 * x := by grind

/-! `xs[i]`, `xs[i]?` and `xs[i]!` are Lean's own, and they mean what the page says. -/
example (xs : Array Nat) (i : Nat) (h : i < xs.size) : xs[i]? = some xs[i] ∧ xs[i]! = xs[i] := by simp [h]
example (xs : Array Nat) (i : Nat) (h : ¬ i < xs.size) : xs[i]? = none ∧ xs[i]! = default := by simp [h]

/-- The rule for compiled code accepts a program that always says "out of memory". So a function that needs no memory, like
`double`, should get the stronger promise, without that way out. -/
theorem always_giving_up_passes (f : UInt64 → UInt64) : CompiledRight (fun _ => .outOfMemory) f := fun _ => .inr rfl

/-- A wrong answer never passes. -/
theorem wrong_answer_fails (f : UInt64 → UInt64) (x y : UInt64) (ne : y ≠ f x) : ¬ CompiledRight (fun _ => .ok y) f := by
  intro h; rcases h x with h | h <;> simp_all

end Tests
