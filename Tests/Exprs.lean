import Tests.Values
import Lean.Expr

/-! Lean's own names, levels and expressions. Lean works out a number when it makes one of these, with a hash and a few answers in it, and keeps that number in the same cell. So a function that looks into one has to know that the
number is there, and it can also ask for it. `X86/Exprs.lean` and `Arm/Exprs.lean` compile the functions here, and some from Lean itself just as they are.

The rest of this file makes values to try them on. -/

namespace Tests.Exprs
open Lean

/-- Whether it's a `have` is in the cell, behind the number and all the links. -/
def isHave (e : @& Expr) : Bool := match e with | .letE _ _ _ _ nondep => nondep | _ => false
/-- That's one bit of the number. Without it, somebody would have to go through the whole expression. -/
def hasFVar (e : @& Expr) : Bool := e.hasFVar
/-- All of the number, for an expression and for one in it. -/
def bothData (e : @& Expr) : UInt64 := match e with | .app f _ => f.data.wrappingAdd e.data | _ => e.data
/-- **Math:** hash(anonymous) = 1723

A name without parts has no cell, so nothing gets loaded there. -/
def hashOf (n : @& Name) : UInt64 := n.hash
/-- How many `succ` there are around a level. -/
def ups (l : @& Level) (n : UInt64) : UInt64 := match l with | .succ l => ups l (n.wrappingAdd 1) | _ => n

/-- These get the value to keep, and clean up what's left of it. Here it asks for two numbers, and for the same one twice. -/
def hashes (n : Name) : List UInt64 := match n with | .str p _ => [p.hash, n.hash] | n => [n.hash, n.hash]
/-- **Math:** remember(p.s, h) = remember(p, h xor hash(p.s)), and for any other n, remember(n, h) = (h, n) -/
def remember (n : Name) (h : UInt64) : UInt64 × Name := match n with | .str p _ => remember p (h.xor n.hash) | n => (h, n)
/-- With a hash that's another one, two names are different. So most of the time nobody has to look any further. -/
def firstWith (ns : List Name) (h : UInt64) : Option Name := match ns with | [] => none | n :: ns => if n.hash == h then some n else firstWith ns h

/-! ## Values to try them on

The scripts put these in memory as Lean would. A cell is `{"tag": …, "links": […], "inside": […]}`, with the boxes behind the links, and the number that Lean worked out comes first there. -/

def sayCell (tag : Nat) (links : List String) (kept : UInt64) (more : List Nat := []) : String :=
  let boxes := (List.range 8).map (fun i => (kept.toNat >>> (8 * i)) % 256) ++ more
  s!"\{\"tag\":{tag},\"links\":[{",".intercalate links}],\"inside\":{boxes}}"
def sayPlain (tag : Nat) (links : List String) : String := s!"\{\"tag\":{tag},\"links\":[{",".intercalate links}],\"inside\":[]}"
def sayNat (n : Nat) : String := s!"\{\"nat\":{n}}"
def sayText (s : String) : String := s!"\{\"text\":{(Json.str s).compress}}"
def sayList {α : Type} (one : α → String) : List α → String
  | [] => sayPlain 0 []
  | x :: xs => sayPlain 1 [one x, sayList one xs]

def sayName : Name → String
  | .anonymous => sayPlain 0 []
  | n@(.str p s) => sayCell 1 [sayName p, sayText s] n.hash
  | n@(.num p i) => sayCell 2 [sayName p, sayNat i] n.hash
def sayLevel : Level → String
  | .zero => sayPlain 0 []
  | l@(.succ a) => sayCell 1 [sayLevel a] l.data
  | l@(.max a b) => sayCell 2 [sayLevel a, sayLevel b] l.data
  | l@(.imax a b) => sayCell 3 [sayLevel a, sayLevel b] l.data
  | l@(.param n) => sayCell 4 [sayName n] l.data
  | l@(.mvar n) => sayCell 5 [sayName n.name] l.data
/-- How many levels sit one in another, and how many expressions. The stack that a function needs can depend on that. -/
def high : Level → Nat
  | .succ a => high a + 1
  | .max a b | .imax a b => max (high a) (high b) + 1
  | _ => 0
def tall : Expr → Nat
  | .app a b | .lam _ a b _ | .forallE _ a b _ => max (tall a) (tall b) + 1
  | .letE _ a b c _ => max (tall a) (max (tall b) (tall c)) + 1
  | .mdata _ a | .proj _ _ a => tall a + 1
  | _ => 0
def sayInfo : BinderInfo → Nat | .default => 0 | .implicit => 1 | .strictImplicit => 2 | .instImplicit => 3
def sayExpr (e : Expr) : String :=
  match e with
  | .bvar i => sayCell 0 [sayNat i] e.data
  | .fvar n => sayCell 1 [sayName n.name] e.data
  | .mvar n => sayCell 2 [sayName n.name] e.data
  | .sort l => sayCell 3 [sayLevel l] e.data
  | .const n ls => sayCell 4 [sayName n, sayList sayLevel ls] e.data
  | .app f a => sayCell 5 [sayExpr f, sayExpr a] e.data
  | .lam n t b i => sayCell 6 [sayName n, sayExpr t, sayExpr b] e.data [sayInfo i]
  | .forallE n t b i => sayCell 7 [sayName n, sayExpr t, sayExpr b] e.data [sayInfo i]
  | .letE n t v b nondep => sayCell 8 [sayName n, sayExpr t, sayExpr v, sayExpr b] e.data [nondep.toNat]
  | .lit (.natVal n) => sayCell 9 [sayPlain 0 [sayNat n]] e.data
  | .lit (.strVal s) => sayCell 9 [sayPlain 1 [sayText s]] e.data
  -- The notes here are always empty.
  | .mdata _ b => sayCell 10 [sayPlain 0 [], sayExpr b] e.data
  | .proj n i b => sayCell 11 [sayName n, sayNat i, sayExpr b] e.data

private def pick {α : Type} (x : α) (xs : List α) : IO α := return match xs[← IO.rand 0 xs.length]? with | some y => y | none => x

/-- Now and then there's a number in there that's too big for a word, if that's allowed. -/
def someName (big : Bool) : Nat → IO Name
  | 0 => return .anonymous
  | size + 1 => do
    if (← IO.rand 0 3) = 0 then return .anonymous
    let p ← someName big size
    if (← IO.rand 0 3) = 0 then return .num p (← pick 0 [1, 7, 2 ^ 62, if big then 2 ^ 64 + 5 else 3])
    return .str p (← pick "a" ["x", "Nat", "succ", "é∀", "", "_hyg", "List"])
def someLevel : Nat → IO Level
  | 0 => return .zero
  | size + 1 => do match ← IO.rand 0 6 with
    | 0 => return .zero
    | 1 | 2 => return .succ (← someLevel size)
    | 3 => return .max (← someLevel size) (← someLevel size)
    | 4 => return .imax (← someLevel size) (← someLevel size)
    | 5 => return .param (← someName false 2)
    | _ => return .mvar ⟨← someName false 2⟩
def someInfo : IO BinderInfo := pick .default [.implicit, .strictImplicit, .instImplicit]
def someExpr (big : Bool) (size : Nat) : IO Expr := do
  match size with
  | 0 => match ← IO.rand 0 6 with
    | 0 => return .bvar (← IO.rand 0 5)
    | 1 => return .fvar ⟨← someName big 2⟩
    | 2 => return .mvar ⟨← someName big 2⟩
    | 3 => return .sort (← someLevel 3)
    | 4 => return .lit (.natVal (← pick 0 [3, 2 ^ 62, if big then 2 ^ 70 else 5]))
    | 5 => return .lit (.strVal (← pick "" ["a", "∀ x"]))
    | _ => return .const (← pick `Nat [`List.nil, `a.b.c]) (← (List.range (← IO.rand 0 2)).mapM fun _ => someLevel 2)
  | size + 1 => match ← IO.rand 0 12 with
    | 0 | 1 | 2 | 3 | 4 | 5 => return .app (← someExpr big size) (← someExpr big (size / 2))
    | 6 => return .lam (← someName big 2) (← someExpr big (size / 2)) (← someExpr big size) (← someInfo)
    | 7 | 8 => return .forallE (← someName big 2) (← someExpr big (size / 2)) (← someExpr big size) (← someInfo)
    | 9 => return .letE (← someName big 2) (← someExpr big (size / 2)) (← someExpr big (size / 2)) (← someExpr big size) ((← IO.rand 0 1) = 0)
    | 10 => return .mdata {} (← someExpr big size)
    | 11 => return .proj (← someName big 2) (← IO.rand 0 3) (← someExpr big size)
    | _ => someExpr big 0

/-- What Lean's own compiled code says for each function, and what kind of thing that is. If the function gets something else too, that comes last. -/
def right : List (String × String × String) → String := fun xs => ",".intercalate (xs.map fun (f, kind, x) => s!"\"{f}\":[\"{kind}\",{x}]")
def sayBool (b : Bool) : String := toString b.toNat

/-- One line for the scripts: what to call the functions with, and all the right answers. The functions that only look come second, and those have no claim about a number that's too big for a word. -/
def exprLine (big : Bool) (e : Expr) : String :=
  let theirs := [("Lean.Expr.isHaveEx", "answer", sayBool e.isHaveEx), ("Lean.Expr.getAppFn", "same", sayExpr e.getAppFn), ("Lean.Expr.getAppNumArgs", "nat", toString e.getAppNumArgs), ("Lean.Expr.hasMVar", "answer", sayBool e.hasMVar),
    ("Lean.Expr.looseBVarRange", "nat", toString e.looseBVarRange), ("Lean.Expr.getNumHeadForalls", "nat", toString e.getNumHeadForalls), ("Lean.Expr.isConstOf", "answer", sayBool (e.isConstOf `Nat) ++ "," ++ sayName `Nat)]
  let ours := if big then [] else [("Exprs.isHave", "register", sayBool (isHave e)), ("Exprs.hasFVar", "register", sayBool (hasFVar e)), ("Exprs.bothData", "register", toString (bothData e))]
  let theirs := theirs ++ [("high", "", toString (tall e))]
  s!"try;{sayExpr e};;\{{right (theirs ++ ours)}}"
def sayWord (x : UInt64) : String := sayCell 0 [] x
def nameLine (big : Bool) (n : Name) : String :=
  let (h, m) := remember n 5
  let theirs := [("Lean.Name.getPrefix", "same", sayName n.getPrefix), ("Lean.Name.isAnonymous", "answer", sayBool n.isAnonymous), ("Exprs.hashes", "same", sayList sayWord (hashes n)),
    ("Exprs.remember", "same", sayPlain 0 [sayWord h, sayName m] ++ ",5")]
  s!"try;{sayName n};;\{{right (theirs ++ if big then [] else [("Exprs.hashOf", "register", toString (hashOf n))])}}"
/-- Half of the time, it asks for a name that isn't there. -/
def namesLine (ns : List Name) (n : Name) : String :=
  s!"try;{sayList sayName ns};;\{{right [("Exprs.firstWith", "same", (match firstWith ns n.hash with | none => sayPlain 0 [] | some m => sayPlain 1 [sayName m]) ++ s!",{n.hash}")]}}"
def levelLine (l : Level) : String :=
  s!"try;{sayLevel l};;\{{right [("Lean.Level.isNeverZero", "answer", sayBool l.isNeverZero), ("high", "", toString (high l)), ("Exprs.ups", "register", toString (ups l 5) ++ ",5")]}}"

def lines : IO (List String) := do
  let exprs ← (List.range 400).mapM fun i => do let big := i % 4 = 0; return exprLine big (← someExpr big (i % 6))
  let names ← (List.range 200).mapM fun i => do let big := i % 4 = 0; return nameLine big (← someName big 4)
  let many ← (List.range 200).mapM fun i => do
    let ns ← (List.range (← IO.rand 0 6)).mapM fun _ => someName true 3
    return namesLine ns (← if i % 2 = 0 then pick `a.b ns else someName true 3)
  return exprs ++ names ++ many ++ (← (List.range 200).mapM fun _ => return levelLine (← someLevel 5))

end Tests.Exprs
