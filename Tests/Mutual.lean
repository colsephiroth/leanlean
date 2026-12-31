import LeanLean.Compiler.Within

/-! Functions that call each other. -/

namespace Tests.Mutual
open LeanLean

/-! ## Only registers -/

mutual
def even (n : Nat) : Bool := match n with
  | 0 => true
  | n + 1 => odd n
def odd (n : Nat) : Bool := match n with
  | 0 => false
  | n + 1 => even n
end

/-- This one calls one of them, and they don't call it back. -/
def evens (n m : Nat) : Bool := if n < 100 ∧ m < 100 then even n && even m else false

@[noinline] def mix (x : UInt64) : UInt64 := x.wrappingMul 5 ^^^ x >>> 7

/-! Three of them, in circles of two and of three, and they call another function too. In some of the calls `n` stays the same. -/
mutual
def first (x : UInt64) (n : Nat) : UInt64 := if n = 0 then mix x else x ^^^ second x n (x.wrappingAdd 1)
termination_by 2 * n
def second (x : UInt64) (n : Nat) (y : UInt64) : UInt64 :=
  if n = 0 then 1 else if n % 3 = 0 then (first y (n - 1)).wrappingMul 5 else if n % 3 = 1 then second y (n - 1) x else third y (n - 1) ^^^ 1
termination_by 2 * n - 1
def third (x : UInt64) (n : Nat) : UInt64 := if n = 0 then 1 else mix (first x (n - 1)) &&& 0xFFFF
termination_by 2 * n
end

/-! What gets smaller here is a pair, and in one of the calls only its second part. -/
mutual
def left (x : UInt64) (n : Nat) : UInt64 := if n = 0 then x else right x n
termination_by (n, 1)
def right (x : UInt64) (n : Nat) : UInt64 := if n = 0 then x else left (x ^^^ x <<< 1) (n - 1)
termination_by (n, 0)
end

/-! ## Numbers of any size, lists and texts -/

mutual
def everyOther (xs : List Nat) : List Nat := match xs with
  | [] => []
  | x :: xs => x :: theOthers xs
def theOthers (xs : List Nat) : List Nat := match xs with
  | [] => []
  | _ :: xs => everyOther xs
end

/-- A tree with any number of branches. -/
inductive Rose where
  | leaf (n : Nat)
  | node (kids : List Rose)
  deriving Inhabited

/-! One goes through a tree, and the other one through a list of trees. -/
mutual
def Rose.total (t : Rose) (sum : Nat) : Nat := match t with
  | .leaf n => sum + n
  | .node kids => totals kids sum
def totals (ts : List Rose) (sum : Nat) : Nat := match ts with
  | [] => sum
  | t :: ts => totals ts (t.total sum)
end

mutual
def Rose.turned (t : Rose) : Rose := match t with
  | .leaf n => .leaf (n + 1)
  | .node kids => .node (allTurned kids [])
def allTurned (ts out : List Rose) : List Rose := match ts with
  | [] => out
  | t :: ts => allTurned ts (t.turned :: out)
end

/-! Here two types have each other in them. -/
mutual
inductive Term where
  | var (n : Nat)
  | call (f : Nat) (args : Args)
inductive Args where
  | none
  | more (t : Term) (rest : Args)
end

mutual
def Term.text (t : Term) : String := match t with
  | .var n => "x" ++ toString n
  | .call f args => "f" ++ toString f ++ "(" ++ args.text ++ ")"
def Args.text (args : Args) : String := match args with
  | .none => ""
  | .more t .none => t.text
  | .more t rest => t.text ++ ", " ++ rest.text
end

/-! ## With more numbers than registers -/

/-! The numbers trade places on the way, so each call puts all of them somewhere else on the stack. -/
mutual
def there (a b c d e f g h n : Nat) : UInt64 :=
  match n with
  | 0 => .wrappingAdd (.wrappingMul (.ofNat (a % 1000)) 3) (.ofNat (h % 1000))
  | n + 1 => .wrappingAdd (back b c d e f g h a n) 1
def back (a b c d e f g h n : Nat) : UInt64 :=
  match n with
  | 0 => .wrappingAdd (.wrappingMul (.ofNat (b % 1000)) 5) (.ofNat (g % 1000))
  | n + 1 => .wrappingMul (there h g f e d c b a n) 7
end

/-! ## Asking for memory -/

/-! Each of them holds a block while the other one runs, and then it goes back. -/
mutual
def holdSmall (n : Nat) : New Nat := do
  match n with
  | 0 => return 0
  | n + 1 =>
    let ⟨b, _⟩ ← Buf.new 32
    let k ← holdLarge n
    if k < 1000000 then return k + b.size else return 0
def holdLarge (n : Nat) : New Nat := do
  match n with
  | 0 => return 0
  | n + 1 =>
    let ⟨b, _⟩ ← Buf.new 48
    let k ← holdSmall n
    if k < 1000000 then return k + b.size else return 0
end

/-! ## Functions that nobody proved to end -/

/-! Hofstadter's two sequences. Each inner call has another one inside of its argument. -/
mutual
partial def female (n : UInt64) : UInt64 := if n == 0 then 1 else n.wrappingSub (male (female (n.wrappingSub 1)))
partial def male (n : UInt64) : UInt64 := if n == 0 then 0 else n.wrappingSub (female (male (n.wrappingSub 1)))
end

def couple (n : UInt64) : UInt64 := female n ^^^ male n <<< 32

/-! A text with brackets as a tree, and back. A 0 opens, a 1 closes, and all others are numbers. -/
mutual
partial def read (xs : List Nat) : Rose × List Nat := match xs with
  | [] => (.node [], [])
  | 0 :: xs => let (kids, rest) := readAll xs; (.node kids, rest)
  | n :: xs => (.leaf n, xs)
partial def readAll (xs : List Nat) : List Rose × List Nat := match xs with
  | [] => ([], [])
  | 1 :: xs => ([], xs)
  | xs => let (t, rest) := read xs; let (ts, rest) := readAll rest; (t :: ts, rest)
end

mutual
partial def write (t : Rose) (rest : List Nat) : List Nat := match t with
  | .leaf n => n :: rest
  | .node kids => 0 :: writeAll kids (1 :: rest)
partial def writeAll (ts : List Rose) (rest : List Nat) : List Nat := match ts with
  | [] => rest
  | t :: ts => write t (writeAll ts rest)
end

/-- With all brackets closed. -/
def tidy (xs : List Nat) : List Nat := let (t, rest) := read xs; write t rest

/-! The loop calls the function that it's in, and that one starts the loop again. -/

/-- How many ways there are to write `n` as a sum, where the order counts. -/
partial def sums (n : Nat) : Nat := Id.run do
  let mut ways := 1
  for i in [1:n] do ways := ways + sums i
  return ways

partial def nested (n m : UInt64) : UInt64 := Id.run do
  let mut n := n
  let mut out := m
  while n > m do
    n := n / 2
    out := out.wrappingAdd (nested n (m.wrappingAdd 1))
  return out

/-- With `partial_fixpoint`, Lean knows what it is if it ends. -/
def addUp (fuel : Nat) (xs : List Nat) : Option Nat := do
  let mut sum := 0
  for x in xs do sum := sum + (← if x = 0 then some fuel else addUp fuel [x / 2])
  return sum
partial_fixpoint

end Tests.Mutual
