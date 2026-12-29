/-! Words that don't fit, on purpose. `Words.lean` says what the explorer has to find in here. Each one is a mistake that somebody could make, or one that's been made. -/

namespace Explorer.Tests.Wrong

/-- Twice a number.

**Math:** twice(n) = 2n

**English:** it adds the number to itself.

**Extra:** a function whose words are all there. -/
def twice (n : Nat) : Nat := n + n

/-- How far two numbers are apart.

**Math:** apart(a, b) = |a − b|

**English:** the larger one minus the smaller one.

**Extra:** a function with two ways, and only one of them has words.

**Ways:**
- `a < b`: it's `b - a`.
  Why: `b` is the larger one. -/
def apart (a b : Nat) : Nat := if a < b then b - a else a - b

/-- The larger one.

**Math:** larger(a, b) = max(a, b)

**English:** the larger one of two numbers.

**Extra:** somebody changed the question from `a ≤ b` to `a < b` and left the words as they were.

**Ways:**
- `a ≤ b`: it's `b`.
  Why: `b` is at least as large.
- `else`: it's `a`.
  Why: then `a` is larger. -/
def larger (a b : Nat) : Nat := if a < b then b else a

def noWords (n : Nat) : Nat := n

/-- It has words, but none that say what it is or what it's for. -/
def fewWords (n : Nat) : Nat := n

/-- **Math:** apart(a, b) = apart(b, a)

**English:** it doesn't matter which one comes first.

**Extra:** a proof with a step that nobody explains, one without a reason, and words for a step that's gone.

**Proof:** look at which one is smaller.
- `small`: `a` is smaller.
  Why: that's one of the two cases.
- `a < b`: both are `b - a`. -/
theorem apart_comm (a b : Nat) : apart a b = apart b a := by
  unfold apart
  by_cases h : a < b
  · have other : ¬ b < a := by omega
    rw [ite_eq_left h, ite_eq_right other]
  · rw [ite_eq_right h]
    split <;> omega

/-- **Math:** n < 2n if n > 0

**English:** twice a number is larger than the number.

**Extra:** a claim with a condition that the words leave out.

**Proof:** adding something makes it larger.

```lean
example : 3 < twice 3 := twice_larger 3 (by decide)
example : 0 < twice 0 := by decide
```

```lean refused: decide
example : 0 < twice 0 := by decide
```

```lean refused: Unknown identifier
example : 3 < twice 3 := by decide
```
-/
theorem twice_larger (n : Nat) (positive : 0 < n) : n < twice n := by unfold twice; omega

/-- **Math:** 2n = n + n

**English:** it's `twice_is_double` under another name, and nothing is called that.

**Extra:** a name that isn't there.

**Proof:** that's how `twice` is defined. -/
theorem twice_eq (n : Nat) : twice n = n + n := rfl

/-- **Math:** apart(a, b) ≤ a + b

**English:** two numbers are never further apart than both together.

**Extra:** one explanation for several small steps. Lean has a new one, and one of those with words is gone.

**Proof:** both answers are small enough.
- `one`, `other`, `third`: taking away gives less.
  Why: that's how it goes with natural numbers.
- `a < b`, `¬a < b`: so it holds both ways.
  Why: the answer is one of the two. -/
theorem apart_le (a b : Nat) : apart a b ≤ a + b := by
  have one : b - a ≤ a + b := by omega
  have other : a - b ≤ a + b := by omega
  have added : 0 ≤ a := by omega
  unfold apart
  split
  · exact one
  · exact other

end Explorer.Tests.Wrong
