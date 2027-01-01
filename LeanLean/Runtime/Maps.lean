import Std.Data.HashMap
import Lean
/-! # Hash maps without deep recursion

A hash map has a row of lists, and each thing in the map is in one of them. `AssocList.erase` and `AssocList.replace` go down such a list and call themselves for what comes after, so they need more stack for a
longer list. How long the longest one is nobody can see from the outside, and then a claim couldn't say how much stack is enough.

Here are the same functions as loops. They put what they've passed on a list of its own, the last one first, and at the end `onto` puts that back. For each of them there's a proof that it's the same function as
Lean's, and the reader takes these instead. A cell that gets passed is used again right away, so none of this asks for new memory.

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

/-! Lean calls what's behind these three, and doesn't write it out where it's used. These are calls too. So a function that puts something in a map at several places has the code for that only once.

Each of them takes the map apart first, and then it takes the one list out of the row that the key belongs to. After that nobody else has the row, so that list can change where it is. Looking at the row again later would give it two
owners, and then every change would copy all of it. -/

@[noinline, irreducible] def insert [BEq α] [Hashable α] (m : DHashMap α β) (a : α) (b : β a) : DHashMap α β :=
  match m with
  | ⟨⟨size, buckets⟩, there⟩ =>
    let at' := mkIdx buckets.size there.size_buckets_pos (hash a)
    let list := buckets[at'.1]'at'.2
    if has : list.contains a then
      let others := buckets.uset at'.1 .nil at'.2
      ⟨⟨size, others.uset at'.1 (list.replace a b) (by simpa [others] using at'.2)⟩, by
        have h := DHashMap.Raw.WF.insert₀ (h := there.size_buckets_pos) (a := a) (b := b) there
        have same : Raw₀.insert ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a b = ⟨⟨size, others.uset at'.1 (list.replace a b) (by simpa [others] using at'.2)⟩, by simpa [others] using there.size_buckets_pos⟩ := ite_eq_left has
        rwa [same] at h⟩
    else
      let more := buckets.uset at'.1 (.cons a b list) at'.2
      let grown := Raw₀.expandIfNecessary ⟨⟨size + 1, more⟩, by simpa [more] using there.size_buckets_pos⟩
      ⟨grown.1, by
        have h := DHashMap.Raw.WF.insert₀ (h := there.size_buckets_pos) (a := a) (b := b) there
        have same : Raw₀.insert ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a b = grown := ite_eq_right has
        rwa [same] at h⟩
@[noinline, irreducible] def insertIfNew [BEq α] [Hashable α] (m : DHashMap α β) (a : α) (b : β a) : DHashMap α β :=
  match m with
  | ⟨⟨size, buckets⟩, there⟩ =>
    let at' := mkIdx buckets.size there.size_buckets_pos (hash a)
    let list := buckets[at'.1]'at'.2
    if has : list.contains a then ⟨⟨size, buckets⟩, there⟩
    else
      let more := buckets.uset at'.1 (.cons a b list) at'.2
      let grown := Raw₀.expandIfNecessary ⟨⟨size + 1, more⟩, by simpa [more] using there.size_buckets_pos⟩
      ⟨grown.1, by
        have h := DHashMap.Raw.WF.insertIfNew₀ (h := there.size_buckets_pos) (a := a) (b := b) there
        have same : Raw₀.insertIfNew ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a b = grown := ite_eq_right has
        rwa [same] at h⟩
@[noinline, irreducible] def remove [BEq α] [Hashable α] (m : DHashMap α β) (a : α) : DHashMap α β :=
  match m with
  | ⟨⟨size, buckets⟩, there⟩ =>
    let at' := mkIdx buckets.size there.size_buckets_pos (hash a)
    let list := buckets[at'.1]'at'.2
    if has : list.contains a then
      let others := buckets.uset at'.1 .nil at'.2
      ⟨⟨size - 1, others.uset at'.1 (list.erase a) (by simpa [others] using at'.2)⟩, by
        have h := DHashMap.Raw.WF.erase₀ (h := there.size_buckets_pos) (a := a) there
        have same : Raw₀.erase ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a = ⟨⟨size - 1, others.uset at'.1 (list.erase a) (by simpa [others] using at'.2)⟩, by simpa [others] using there.size_buckets_pos⟩ := ite_eq_left has
        rwa [same] at h⟩
    else ⟨⟨size, buckets⟩, there⟩

/-- **Math:** inside(m) = inside(n) ⇒ m = n

**English:** A map is what's in it, and a proof that everything is where it should be. There's only one proof of that. -/
theorem same_inside [BEq α] [Hashable α] {m n : DHashMap α β} (h : m.inner = n.inner) : m = n := by cases m; cases n; cases h; rfl

/-- **Math:** Lean's insert = insert

**English:** It's Lean's function under a name that keeps it a call, and that says plainly when it looks at the row of lists. -/
theorem insert_eq.{a, b} : @DHashMap.insert.{a, b} = @insert.{a, b} := by
  funext α β _ _ m a b
  obtain ⟨⟨size, buckets⟩, there⟩ := m
  unfold insert DHashMap.insert
  apply same_inside
  dsimp only
  split <;> rename_i has
  · exact congrArg Subtype.val (show Raw₀.insert ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a b = ⟨_, _⟩ from ite_eq_left has)
  · exact congrArg Subtype.val (show Raw₀.insert ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a b = Raw₀.expandIfNecessary _ from ite_eq_right has)
/-- **Math:** Lean's insertIfNew = insertIfNew

**English:** The same for putting something in only if the key isn't there yet. A set of keys does that. -/
theorem insertIfNew_eq.{a, b} : @DHashMap.insertIfNew.{a, b} = @insertIfNew.{a, b} := by
  funext α β _ _ m a b
  obtain ⟨⟨size, buckets⟩, there⟩ := m
  unfold insertIfNew DHashMap.insertIfNew
  apply same_inside
  dsimp only
  split <;> rename_i has
  · exact congrArg Subtype.val (show Raw₀.insertIfNew ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a b = ⟨_, _⟩ from ite_eq_left has)
  · exact congrArg Subtype.val (show Raw₀.insertIfNew ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a b = Raw₀.expandIfNecessary _ from ite_eq_right has)
/-- **Math:** Lean's erase = remove

**English:** The same for taking something out. -/
theorem remove_eq.{a, b} : @DHashMap.erase.{a, b} = @remove.{a, b} := by
  funext α β _ _ m a
  obtain ⟨⟨size, buckets⟩, there⟩ := m
  unfold remove DHashMap.erase
  apply same_inside
  dsimp only
  split <;> rename_i has
  · exact congrArg Subtype.val (show Raw₀.erase ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a = ⟨_, _⟩ from ite_eq_left has)
  · exact congrArg Subtype.val (show Raw₀.erase ⟨⟨size, buckets⟩, there.size_buckets_pos⟩ a = ⟨_, _⟩ from ite_eq_right has)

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
