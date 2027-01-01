import Std.Data.HashMap
import LeanLean.Lint.PanicMath
/-! # Hash maps without deep recursion

A hash map has a row of lists, and each thing in the map is in one of them. `AssocList.erase` and `AssocList.replace` go down such a list and call themselves for what comes after, so they need more stack for a
longer list. How long the longest one is nobody can see from the outside, and then a claim couldn't say how much stack is enough.

Here are the same functions as loops. They put what they've passed on a list of its own, the last one first, and at the end `onto` puts that back. For each of them there's a proof that it's the same function as
Lean's, and the reader takes these instead. If nobody else has the list, then its cells get used again, and all of this takes one new cell at most, however long the list is.

The second half is about the row. Changing one list in it where it is takes that nobody else has the row at that moment, and the way Lean writes these functions, that isn't so yet when they look something up.

`Nat.nextPowerOfTwo` is here too. It says how many lists a new map gets, and its loop has a private name in Lean. -/

open Std Std.DHashMap.Internal

namespace LeanLean.Maps
universe u v
variable {α : Type u} {β : α → Type v}

/-- Put the things in `seen` back in front of a list. The last one that was seen comes first. -/
def onto : AssocList α β → AssocList α β → AssocList α β
  | .nil, l => l
  | .cons k v seen, l => onto seen (.cons k v l)

/-- Leave out the thing with the key `a`, and put `seen` in front. -/
def eraseFrom [BEq α] (a : α) (seen : AssocList α β) : AssocList α β → AssocList α β
  | .nil => onto seen .nil
  | .cons k v l => bif k == a then onto seen l else eraseFrom a (.cons k v seen) l
def erase [BEq α] (a : α) (l : AssocList α β) : AssocList α β := eraseFrom a .nil l

/-- **Math:** eraseFrom(a, seen, l) = onto(seen, l without a)

**English:** What has been passed stays as it was, and the rest is what Lean's `erase` makes of it. -/
theorem eraseFrom_eq [BEq α] (a : α) (seen l : AssocList α β) : eraseFrom a seen l = onto seen (l.erase a) := by
  induction l generalizing seen with
  | nil => rfl
  | cons k v l ih => simp only [eraseFrom, AssocList.erase]; cases k == a <;> simp [ih, onto]

/-- **Math:** Lean's erase = erase

**English:** The loop takes the same thing out of a list as Lean's function does, for keys and values of any type. -/
theorem erase_eq.{a, b} : @AssocList.erase.{a, b} = @erase.{b, a} := by funext α β _ a l; exact (eraseFrom_eq a .nil l).symm

/-- Put `b` in the place of what's there for the key `a`, and put `seen` in front. -/
def replaceFrom [BEq α] (a : α) (b : β a) (seen : AssocList α β) : AssocList α β → AssocList α β
  | .nil => onto seen .nil
  | .cons k v l => bif k == a then onto seen (.cons a b l) else replaceFrom a b (.cons k v seen) l
def replace [BEq α] (a : α) (b : β a) (l : AssocList α β) : AssocList α β := replaceFrom a b .nil l

/-- **Math:** replaceFrom(a, b, seen, l) = onto(seen, l with b for a)

**English:** What has been passed stays as it was, and the rest is what Lean's `replace` makes of it. -/
theorem replaceFrom_eq [BEq α] (a : α) (b : β a) (seen l : AssocList α β) : replaceFrom a b seen l = onto seen (l.replace a b) := by
  induction l generalizing seen with
  | nil => rfl
  | cons k v l ih => simp only [replaceFrom, AssocList.replace]; cases k == a <;> simp [ih, onto]

/-- **Math:** Lean's replace = replace

**English:** The loop puts the new value in the same place as Lean's function does, for keys and values of any type. -/
theorem replace_eq.{a, b} : @AssocList.replace.{a, b} = @replace.{b, a} := by funext α β _ a b l; exact (replaceFrom_eq a b .nil l).symm

/-- Twice as many lists, with everything from the old ones in them. That's Lean's own function, and this one gets called, and not written out where it's used. A map rarely has to grow, and it's a lot of code, so there wouldn't be enough
registers left for the rest of `insert`. -/
@[noinline, irreducible] def grow [Hashable α] (data : { d : Array (AssocList α β) // 0 < d.size }) : { d : Array (AssocList α β) // 0 < d.size } := Raw₀.expand data
/-- Grow if there are more than three things for four lists. -/
@[inline] def expandIfNecessary [BEq α] [Hashable α] (m : Raw₀ α β) : Raw₀ α β :=
  let ⟨⟨size, buckets⟩, there⟩ := m
  if size * 4 / 3 ≤ buckets.size then ⟨⟨size, buckets⟩, there⟩ else
    let ⟨more, there⟩ := grow ⟨buckets, there⟩
    ⟨⟨size, more⟩, there⟩

/-- **Math:** Lean's expandIfNecessary = expandIfNecessary

**English:** It's the same function, and only the part that makes a map grow has another name. -/
theorem expandIfNecessary_eq.{a, b} : @Raw₀.expandIfNecessary.{a, b} = @expandIfNecessary.{a, b} := by funext α β _ _ m; unfold expandIfNecessary grow; rfl

/-- **Math:** what's in (x if c, otherwise y) = (what's in x if c, otherwise what's in y)

**English:** Asking first and then looking inside gives the same as looking inside both and then asking. -/
theorem under (c : Bool) (m : Raw₀ α β) {x y : Raw₀ α β} (h : m = if c then x else y) : m.1 = if c then x.1 else y.1 := by cases c <;> exact congrArg (·.1) h

/-! Each of these gets the one list that the key belongs to, and the row that it's from. Whoever calls them has to look the list up first, and then hands the row over. After that nobody else has the row, so this can change one list in it where
it is. To look at the row again in between would give it two owners, and then every change would copy all of it. -/

/-- Put something in, where `list` is the one in place `i` that the key belongs to. If the key is there already, then it gets the new value. -/
@[noinline, irreducible] def insertAt [BEq α] [Hashable α] (a : α) (b : β a) (size : Nat) (buckets : Array (AssocList α β)) (i : USize) (there : i.toNat < buckets.size) (list : AssocList α β) : DHashMap.Raw α β :=
  if list.contains a then ⟨size, (buckets.uset i .nil there).uset i (list.replace a b) (by simpa using there)⟩
  else (Raw₀.expandIfNecessary ⟨⟨size + 1, buckets.uset i (.cons a b list) there⟩, by simpa using Nat.zero_lt_of_lt there⟩).1
/-- Put something in, unless the key is there already. -/
@[noinline, irreducible] def insertIfNewAt [BEq α] [Hashable α] (a : α) (b : β a) (size : Nat) (buckets : Array (AssocList α β)) (i : USize) (there : i.toNat < buckets.size) (list : AssocList α β) : DHashMap.Raw α β :=
  if list.contains a then ⟨size, buckets⟩
  else (Raw₀.expandIfNecessary ⟨⟨size + 1, buckets.uset i (.cons a b list) there⟩, by simpa using Nat.zero_lt_of_lt there⟩).1
-- Lean's own `erase` says `size - 1` too. This only happens if the key is in one of the lists, and then the size isn't 0.
set_option linter.panic false in
/-- Take something out, if it's there. -/
@[noinline, irreducible] def removeAt [BEq α] [Hashable α] (a : α) (size : Nat) (buckets : Array (AssocList α β)) (i : USize) (there : i.toNat < buckets.size) (list : AssocList α β) : DHashMap.Raw α β :=
  if list.contains a then ⟨size - 1, (buckets.uset i .nil there).uset i (list.erase a) (by simpa using there)⟩ else ⟨size, buckets⟩

/-! That's what Lean's own functions do, so everything is still where it should be afterwards. -/

theorem insertAt_is [BEq α] [Hashable α] (size : Nat) (buckets : Array (AssocList α β)) (there : 0 < buckets.size) (a : α) (b : β a) :
    (Raw₀.insert ⟨⟨size, buckets⟩, there⟩ a b).1 = insertAt a b size buckets (mkIdx buckets.size there (hash a)).1 (mkIdx buckets.size there (hash a)).2 (buckets[(mkIdx buckets.size there (hash a)).1]'(mkIdx buckets.size there (hash a)).2) := by
  unfold insertAt
  exact under _ (Raw₀.insert ⟨⟨size, buckets⟩, there⟩ a b) rfl
theorem insertIfNewAt_is [BEq α] [Hashable α] (size : Nat) (buckets : Array (AssocList α β)) (there : 0 < buckets.size) (a : α) (b : β a) :
    (Raw₀.insertIfNew ⟨⟨size, buckets⟩, there⟩ a b).1 = insertIfNewAt a b size buckets (mkIdx buckets.size there (hash a)).1 (mkIdx buckets.size there (hash a)).2 (buckets[(mkIdx buckets.size there (hash a)).1]'(mkIdx buckets.size there (hash a)).2) := by
  unfold insertIfNewAt
  exact under _ (Raw₀.insertIfNew ⟨⟨size, buckets⟩, there⟩ a b) rfl
theorem removeAt_is [BEq α] [Hashable α] (size : Nat) (buckets : Array (AssocList α β)) (there : 0 < buckets.size) (a : α) :
    (Raw₀.erase ⟨⟨size, buckets⟩, there⟩ a).1 = removeAt a size buckets (mkIdx buckets.size there (hash a)).1 (mkIdx buckets.size there (hash a)).2 (buckets[(mkIdx buckets.size there (hash a)).1]'(mkIdx buckets.size there (hash a)).2) := by
  unfold removeAt
  exact under _ (Raw₀.erase ⟨⟨size, buckets⟩, there⟩ a) rfl

/-! Lean calls what's behind these three, and doesn't write it out where it's used. These are calls too. So a function that puts something in a map at several places has the code for that only once. -/

@[noinline, irreducible] def insert [BEq α] [Hashable α] (m : DHashMap α β) (a : α) (b : β a) : DHashMap α β :=
  match m with
  | ⟨⟨size, buckets⟩, there⟩ => ⟨insertAt a b size buckets (mkIdx buckets.size there.size_buckets_pos (hash a)).1 (mkIdx buckets.size there.size_buckets_pos (hash a)).2 (buckets[(mkIdx buckets.size there.size_buckets_pos (hash a)).1]'(mkIdx buckets.size there.size_buckets_pos (hash a)).2), insertAt_is size buckets there.size_buckets_pos a b ▸ .insert₀ there⟩
@[noinline, irreducible] def insertIfNew [BEq α] [Hashable α] (m : DHashMap α β) (a : α) (b : β a) : DHashMap α β :=
  match m with
  | ⟨⟨size, buckets⟩, there⟩ => ⟨insertIfNewAt a b size buckets (mkIdx buckets.size there.size_buckets_pos (hash a)).1 (mkIdx buckets.size there.size_buckets_pos (hash a)).2 (buckets[(mkIdx buckets.size there.size_buckets_pos (hash a)).1]'(mkIdx buckets.size there.size_buckets_pos (hash a)).2), insertIfNewAt_is size buckets there.size_buckets_pos a b ▸ .insertIfNew₀ there⟩
@[noinline, irreducible] def remove [BEq α] [Hashable α] (m : DHashMap α β) (a : α) : DHashMap α β :=
  match m with
  | ⟨⟨size, buckets⟩, there⟩ => ⟨removeAt a size buckets (mkIdx buckets.size there.size_buckets_pos (hash a)).1 (mkIdx buckets.size there.size_buckets_pos (hash a)).2 (buckets[(mkIdx buckets.size there.size_buckets_pos (hash a)).1]'(mkIdx buckets.size there.size_buckets_pos (hash a)).2), removeAt_is size buckets there.size_buckets_pos a ▸ .erase₀ there⟩

/-- **Math:** inside(m) = inside(n) ⇒ m = n

**English:** A map is what's in it, and a proof that everything is where it should be. There's only one proof of that. -/
theorem same_inside [BEq α] [Hashable α] {m n : DHashMap α β} (h : m.inner = n.inner) : m = n := by cases m; cases n; cases h; rfl

/-- **Math:** Lean's insert = insert

**English:** It's Lean's function under a name that keeps it a call, and that says plainly when it looks at the row of lists. -/
theorem insert_eq.{a, b} : @DHashMap.insert.{a, b} = @insert.{a, b} := by
  funext α β _ _ m a b
  obtain ⟨⟨size, buckets⟩, there⟩ := m
  unfold insert
  exact same_inside (insertAt_is size buckets there.size_buckets_pos a b)
/-- **Math:** Lean's insertIfNew = insertIfNew

**English:** The same for putting something in only if the key isn't there yet. A set of keys does that. -/
theorem insertIfNew_eq.{a, b} : @DHashMap.insertIfNew.{a, b} = @insertIfNew.{a, b} := by
  funext α β _ _ m a b
  obtain ⟨⟨size, buckets⟩, there⟩ := m
  unfold insertIfNew
  exact same_inside (insertIfNewAt_is size buckets there.size_buckets_pos a b)
/-- **Math:** Lean's erase = remove

**English:** The same for taking something out. -/
theorem remove_eq.{a, b} : @DHashMap.erase.{a, b} = @remove.{a, b} := by
  funext α β _ _ m a
  obtain ⟨⟨size, buckets⟩, there⟩ := m
  unfold remove
  exact same_inside (removeAt_is size buckets there.size_buckets_pos a)
/-- Double `p` until it's at least `n`. -/
def powerFrom (n p : Nat) (h : 0 < p) : Nat := if p < n then powerFrom n (p * 2) (Nat.mul_pos h (by decide)) else p
termination_by n - p
/-- The first of 1, 2, 4, 8, … that's at least `n`. -/
def power (n : Nat) : Nat := powerFrom n 1 (by decide)

open Lean in
/-- The loop in Lean's `Nat.nextPowerOfTwo`. Its name is private, so this writes the whole name down. -/
local elab "theirs%" : term => return mkConst (mkPrivateNameCore `Init.Data.Nat.Power2.Basic `Nat.nextPowerOfTwo.go)
open Lean in
/-- One turn of that loop, the way Lean proves it. -/
local elab "theirTurn%" : term => do
  let some turn ← Meta.getUnfoldEqnFor? (mkPrivateNameCore `Init.Data.Nat.Power2.Basic `Nat.nextPowerOfTwo.go) (nonRec := true) | throwError "Lean's `Nat.nextPowerOfTwo` has changed."
  return mkConst turn

theorem their_turn (n p : Nat) (h : 0 < p) : theirs% n p h = if p < n then theirs% n (p * 2) (Nat.mul_pos h (by decide)) else p := theirTurn% n p h
theorem powerFrom_eq (n p : Nat) (h : 0 < p) : theirs% n p h = powerFrom n p h := by fun_induction powerFrom n p h <;> rw [their_turn] <;> simp [*]

/-- **Math:** Lean's nextPowerOfTwo = power

**English:** Both double a number until it's big enough, so they end at the same one. -/
theorem power_eq : Nat.nextPowerOfTwo = power := funext fun n => powerFrom_eq n 1 _

end LeanLean.Maps
