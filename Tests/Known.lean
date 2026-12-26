import Tests.Rules

/-! Does Lean find the proof for a rule, and does it say so if it doesn't? The rules are the ones from `Rules.lean`.

`known` can't make anything up: what it finds is a proof, and Lean checks that. So these are about how handy it is. -/

namespace Tests.Known

/-! ## Plain numbers -/

#guard exactChange 10 7 = 3
#guard discount 50 ⟨20, by known⟩ = 10
#guard discount 50 (off := ⟨20, by known⟩) = 10

/--
error: Lean can't show this here:
  5 ≤ 3
Put an `if _ : …` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example : Nat := exactChange 3 5

/--
error: Lean can't show this here:
  120 ≤ 100
Put an `if _ : …` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example : Nat := discount 50 ⟨120, by known⟩

/--
error: Lean can't show this here:
  [] ≠ []
Put an `if _ : …` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example : UInt64 := firstItem []

/-! ## An `if` around the call

Lean's `if p then a else b` forgets `p` as soon as it has chosen, and `if _ : p then a else b` keeps a proof of it. -/

/--
error: Lean can't show this here:
  b ≤ a
Put an `if _ : …` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example (a b : Nat) : Nat := exactChange a b

/--
error: Lean can't show this here:
  b ≤ a
Put an `if _ : …` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example (a b : Nat) : Option Nat := if _ : b ≤ a then none else some (exactChange a b)

def otherSide (a b : Nat) : Option Nat := if _ : a < b then none else some (exactChange a b)
def elseIf (a b : Nat) : Nat := if _ : a < b then 0 else if b = 0 then a else exactChange a b
def insideAnother (a b c : Nat) : Nat := if _ : b ≤ a then if _ : c ≤ b then exactChange a c else exactChange a b else 0
def withAnd (a b : Nat) : Nat := if _ : 3 < a ∧ b ≤ a then exactChange a b else 0
def withBool (a b : Nat) : Nat := if _ : 3 < a && b ≤ a then exactChange a b else 0
def anEmptyList (xs : List UInt64) : UInt64 := if _ : xs.isEmpty then 0 else firstItem xs
def inLet (a b : Nat) : Nat := if _ : b ≤ a then (let c := exactChange a b; c + 1) else 0
def inFun (xs : List Nat) : List Nat := xs.map fun x => if _ : x ≤ 100 then discount 5 ⟨x, by known⟩ else 0
def inMatch (paid price : Option Nat) : Option Nat := match paid, price with
  | some a, some b => if _ : b ≤ a then some (exactChange a b) else none
  | _, _ => none
/-- It doesn't look into `exactChange` by itself, so the second call needs a `have`. -/
def oneAfterTheOther (a b : Nat) : Nat := if _ : b ≤ a then
    have : exactChange a b ≤ a := by unfold exactChange; omega
    exactChange a (exactChange a b)
  else 0
/-- The rule is for a list, and the proof comes from the `if`. -/
def ownProof (xs : Array Nat) (i : Nat) : Nat := if _ : i < xs.size then xs[i]'(by known) else 0

/-! ## In a `do`

The rest of the function goes behind the `else`. It doesn't have to move to the right for that. -/

def early (a b : Nat) : IO Nat := do
  if _ : a < b then return 0 else
  IO.println "there's enough"
  if a = 100 then return 1
  return exactChange a b

def withThrow (a b : Nat) : Except String Nat := do
  if _ : a < b then throw "that's too little" else
  let c := exactChange a b
  return c + exactChange a b

def withFailure (a b : Nat) : Option Nat := do
  if _ : a < b then failure else
  let c ← some (exactChange a b)
  return c

def inLoop (a : Nat) : Nat := Id.run do
  let mut sum := 0
  for i in [0:20] do
    if _ : a < i then continue else
    sum := sum + exactChange a i
  for i in [0:20] do
    if _ : i ≤ a then sum := sum + exactChange a i else break
  return sum

#guard withThrow 3 5 matches .error "that's too little"
#guard withThrow 5 3 matches .ok 4
#guard withFailure 3 5 = none ∧ withFailure 5 3 = some 2
#guard inLoop 3 = 12

/-! Without that `else`, Lean works out the rest as if it didn't know which way the `if` went, even if one way ends the function. -/

/--
error: Lean can't show this here:
  b ≤ a
Put an `if _ : …` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example (a b : Nat) : IO Nat := do
  if _ : a < b then return 0
  return exactChange a b

/-! ## A rule in the type -/

def alreadyFine (p : Percent) : Nat := discount 50 p
def anotherRule (n : {n : Nat // n < 5}) : Nat := discount 50 ⟨n, by known⟩
def worksOut (p : Percent) : Nat := discount 50 ⟨p / 2, by known⟩
def takesFunction (f : Percent → Nat) (n : Nat) : Nat := if _ : n ≤ 100 then f ⟨n, by known⟩ else 0
def ofPercents (ps : List Percent) : List Nat := ps.map (discount 50 ·)
/-- The rule of `p` is what proves this one. -/
def restOf (p : Percent) : Nat := exactChange 100 p
/-- A rule about a value that has one already. -/
def twoRules (p : {p : Percent // 3 < p.1}) : Nat := exactChange 100 p.1 + exactChange p.1 3
example (p : Percent) : Percent := ⟨p / 2, by known⟩
example : List Percent := [⟨5, by known⟩, ⟨100, by known⟩]

structure Till where
  money : Nat

/-- The rule can be about something that comes before it. -/
def Till.take (t : Till) (n : {n : Nat // n ≤ t.money}) : Till := ⟨t.money - n⟩
def takeIfThere (t : Till) (n : Nat) : Option Till := if _ : n ≤ t.money then some (t.take ⟨n, by known⟩) else none

/-- A rule can be about the parts of a structure. -/
structure Order where
  paid  : Nat
  price : Nat
  ok    : price ≤ paid := by known
def Order.change (o : Order) : Nat := exactChange o.paid o.price o.ok
def order? (paid price : Nat) : Option Order := if _ : price ≤ paid then some { paid, price } else none

/--
error: Lean can't show this here:
  8 ≤ 5
Put an `if _ : …` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example : Order := { paid := 5, price := 8 }

/-! ## In a proof -/

example (a b c : Nat) (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by known
/-- It can be one of several things to try, and doesn't leave a message then. -/
example (p q : Prop) (h : p ∧ q) : q ∨ False := by first | exact absurd rfl (by known) | exact .inl h.2

/--
error: Lean can't show this here:
  a ≤ b
Put an `if _ : …` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example (a b : Nat) : a ≤ b := by known

end Tests.Known
