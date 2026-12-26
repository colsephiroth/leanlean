import Tests.Rules

/-! Does Lean find the proof for a rule, and does it say so if it doesn't? The rules are the ones from `Rules.lean`.

`known` can't make anything up: what it finds is a proof, and Lean checks that. So these are about how handy it is. There's one more thing to watch: an ordinary `if` has to stay just what it was. -/

namespace Tests.Known
open Lean Elab Command

/-! ## Plain numbers -/

#guard exactChange 10 7 = 3
#guard discount 50 20 = 10
#guard discount 50 (off := 20) = 10

/--
error: Lean can't show this here:
  5 ≤ 3
Put an `if` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example : Nat := exactChange 3 5

/--
error: Lean can't show this here:
  120 ≤ 100
Put an `if` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example : Nat := discount 50 120

/--
error: Lean can't show this here:
  [] ≠ []
Put an `if` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example : UInt64 := firstItem []

/-! ## An `if` around the call -/

/--
error: Lean can't show this here:
  b ≤ a
Put an `if` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
def nobodyChecked (a b : Nat) : Nat := exactChange a b

/--
error: Lean can't show this here:
  b ≤ a
Put an `if` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
def wrongSide (a b : Nat) : Option Nat := if b ≤ a then none else some (exactChange a b)

def otherSide (a b : Nat) : Option Nat := if a < b then none else some (exactChange a b)
def elseIf (a b : Nat) : Nat := if a < b then 0 else if b = 0 then a else exactChange a b
def insideAnother (a b c : Nat) : Nat := if b ≤ a then if c ≤ b then exactChange a c else exactChange a b else 0
def withAnd (a b : Nat) : Nat := if 3 < a ∧ b ≤ a then exactChange a b else 0
def withBool (a b : Nat) : Nat := if 3 < a && b ≤ a then exactChange a b else 0
def anEmptyList (xs : List UInt64) : UInt64 := if xs.isEmpty then 0 else firstItem xs
def inLet (a b : Nat) : Nat := if b ≤ a then (let c := exactChange a b; c + 1) else 0
def inFun (xs : List Nat) : List Nat := xs.map fun x => if x ≤ 100 then discount 5 x else 0
def inMatch (paid price : Option Nat) : Option Nat := match paid, price with
  | some a, some b => if b ≤ a then some (exactChange a b) else none
  | _, _ => none
/-- It doesn't look into `exactChange` by itself, so the second call needs a `have`. -/
def oneAfterTheOther (a b : Nat) : Nat := if b ≤ a then
    have : exactChange a b ≤ a := by unfold exactChange; omega
    exactChange a (exactChange a b)
  else 0
/-- The rule is for a list, and the proof comes from the `if`. -/
def ownProof (xs : Array Nat) (i : Nat) : Nat := if i < xs.size then xs[i]'(by known) else 0

/-! ## In a `do`

If one side of an `if` ends the function, the rest knows the answer. -/

def early (a b : Nat) : IO Nat := do
  if a < b then return 0
  IO.println "there's enough"
  if a = 100 then return 1
  return exactChange a b

def withThrow (a b : Nat) : Except String Nat := do
  unless b ≤ a do throw "that's too little"
  let c := exactChange a b
  return c + exactChange a b

def withFailure (a b : Nat) : Option Nat := do
  if a < b then failure
  let c ← some (exactChange a b)
  return c

def inLoop (a : Nat) : Nat := Id.run do
  let mut sum := 0
  for i in [0:20] do
    if a < i then continue
    sum := sum + exactChange a i
  for i in [0:20] do
    unless i ≤ a do break
    sum := sum + exactChange a i
  return sum

#guard withThrow 3 5 matches .error "that's too little"
#guard withThrow 5 3 matches .ok 4
#guard withFailure 3 5 = none ∧ withFailure 5 3 = some 2
#guard inLoop 3 = 12

/-- error: Lean can't show this here:
  b ≤ a
Put an `if` around it that checks this, or prove it above with a `have`. -/
#guard_msgs in
/-- Here nothing ends, so what comes after the `if` can't know more. -/
def bothGoOn (a b : Nat) : IO Nat := do
  if a < b then IO.println "that's too little"
  return exactChange a b

/-! ## A rule in the type -/

def alreadyFine (p : Percent) : Nat := discount 50 p
def anotherRule (n : {n : Nat // n < 5}) : Nat := discount 50 n
def worksOut (p : Percent) : Nat := discount 50 (p / 2)
def takesFunction (f : Percent → Nat) (n : Nat) : Nat := if n ≤ 100 then f n else 0
def ofPercents (ps : List Percent) : List Nat := ps.map (discount 50 ·)
def writtenOut : Nat := discount 50 ⟨20, by omega⟩
/-- The rule of `p` is what proves this one. -/
def restOf (p : Percent) : Nat := exactChange 100 p
/-- A rule about a value that has one already. -/
def twoRules (p : {p : Percent // 3 < p.1}) : Nat := exactChange 100 p.1 + exactChange p.1 3

structure Till where
  money : Nat

/-- The rule can be about something that comes before it. -/
def Till.take (t : Till) (n : {n : Nat // n ≤ t.money}) : Till := ⟨t.money - n⟩
def takeIfThere (t : Till) (n : Nat) : Option Till := if n ≤ t.money then some (t.take n) else none

/-- A rule can be about the parts of a structure. -/
structure Order where
  paid  : Nat
  price : Nat
  ok    : price ≤ paid := by known
def Order.change (o : Order) : Nat := exactChange o.paid o.price o.ok
def order? (paid price : Nat) : Option Order := if price ≤ paid then some { paid, price } else none

/--
error: Lean can't show this here:
  8 ≤ 5
Put an `if` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example : Order := { paid := 5, price := 8 }

inductive Offer where
  | less (off : Percent)
  | free
def half : Offer := .less 50
def half' : Offer := Offer.less 50
def Offer.off : Offer → Nat
  | .less p => p
  | .free => 100
#guard half.off = 50 ∧ half'.off = 50

/-- error: Type mismatch
  "a lot"
has type
  String
but is expected to have type
  Nat -/
#guard_msgs in
example : Nat := discount 50 "a lot"

/-! An answer, or something in a list, says it itself. -/

/-- error: Type mismatch
  n / 2
has type
  Nat
but is expected to have type
  Percent -/
#guard_msgs in
example (n : Nat) : Percent := n / 2
example (p : Percent) : Percent := ⟨p / 2, by known⟩
example : List Percent := [⟨5, by known⟩, ⟨100, by known⟩]

/-! ## In a proof -/

example (a b c : Nat) (h : a ≤ b) (h' : b ≤ c) : a ≤ c := by known
/-- It can be one of several things to try, and doesn't leave a message then. -/
example (p q : Prop) (h : p ∧ q) : q ∨ False := by first | exact absurd rfl (by known) | exact .inl h.2

/--
error: Lean can't show this here:
  a ≤ b
Put an `if` around it that checks this, or prove it above with a `have`.
-/
#guard_msgs in
example (a b : Nat) : a ≤ b := by known

/-! ## An ordinary `if` is what it always was

`ite` is Lean's `if` that forgets the answer, and `dite` the one that keeps it. -/

/-- Which of the two are in there? -/
elab "#ifs_in " f:ident : command => liftTermElabM do
  let some e := (← getConstInfo (← realizeGlobalConstNoOverload f)).value? | throwError "no value"
  let has (c : Name) := (e.find? (·.isConstOf c)).isSome
  logInfo m!"ite: {has ``ite}, dite: {has ``dite}"

def ordinary (a b : Nat) : Nat := if a < b then a else if a = 3 then b else a - b + (if b = 2 then 1 else 0)
def ordinaryDo (a b : Nat) : IO Nat := do
  if a < b then return 0
  unless a = 3 do throw (.userError "no")
  let mut c := 0
  if b = 2 then c := 1
  return c

/-- info: ite: true, dite: false -/
#guard_msgs in #ifs_in ordinary
/-- info: ite: true, dite: false -/
#guard_msgs in #ifs_in ordinaryDo
/-- info: ite: false, dite: true -/
#guard_msgs in #ifs_in refund

end Tests.Known
