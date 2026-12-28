import Tests.X86.Ways

/-! What a claim looks like about a function that answers with a way to do something. -/

namespace Tests.Making
open LeanLean Compile LeanLean.X86

/-- **Math:** if w stands for n in a pool where everything is right, then the code always comes back from w with a word that stands for [n, n], or with 0 if there weren't 48 free boxes in a row. It needs 192 boxes of stack -/
theorem startWith_compiled (n : Nat) (desk w : Word) (others : List Holder) (P : Pool) (h : Fine leanCounts desk P.bytes.out (.value w (made n) :: others)) :
    Makes linux startWith.code leanCounts desk (desk, w, P) (startWith n) others P 48 192 := startWith.compiled n desk w others P h

/-- **Math:** made(i) = made(xs), for every i in `Inhabited (List Nat)` with xs in it

**English:** the instance is the list, with nothing around it. -/
theorem inhabited_is (i : Inhabited (List Nat)) : made i = made i.default := rfl

/-- **Math:** made(i) = cell(0), for every i in `LT Nat`

**English:** what `<` means is only there for the proofs. So the word says nothing about it, and it's the same one for every way to order numbers. The claim about `farBelow` doesn't say more than that either. -/
theorem order_is_nothing (i : LT Nat) : made i = .cell 0 [] := rfl

/-- **Math:** made(it) = made(xs), for a place `it` in a list where xs is still to come -/
theorem place_is (it : Std.Iter (α := Std.Iterators.Types.ListIterator Nat) Nat) : made it = made it.internalState.list := rfl

end Tests.Making

namespace Tests.FromLean
open LeanLean Compile LeanLean.X86

/-- **Math:** for every x, calling the code with x always comes back with (x + 1) mod 2⁶⁴ -/
theorem oneMore_compiled (x : UInt64) : Returns linux oneMore.code x (oneMore x) := oneMore.compiled x

end Tests.FromLean

namespace Tests.Fresh
open LeanLean Compile LeanLean.X86

/-- **Math:** made(i) = made(f), for every i in `Hashable UInt64` with the function f in it -/
theorem hashable_is (lib : Lib linux leanCounts) (i : Hashable UInt64) : made i = made i.hash := rfl

/-! ## The function's own `+`

This function gets a way to add numbers. In the claim and in its proof, `+` still means what it always does. The count of the memory shows it: with the other `+`, that would be any number. -/

def twoOfIt (_ : Add Nat) (x : UInt64) : List UInt64 := [x, x]
compile_def twoOfIt

theorem twoOfIt_room (i : Add Nat) (x : UInt64) : twoOfIt.room i x = 80 := rfl

end Tests.Fresh
