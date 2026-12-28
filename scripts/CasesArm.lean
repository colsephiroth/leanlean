import LeanLean
import Tests.Claims
import WrongArm
import Tests.Arm.Lending
import Tests.Arm.Choices
import Tests.Arm.New
import Tests.Arm.Numbers
import Tests.Arm.Values
import Tests.Arm.Rows
import Tests.Arm.Rules
import Tests.Arm.Making
import Tests.Arm.Named
import Tests.Arm.FromLean
import Tests.Arm.MakingMore
import Tests.Arm.MakingSmall
import Tests.Arm.MakingCalls
import Tests.Arm.AnySize
import Tests.Arm.AnySizeMore
import Tests.Arm.Whole
import Tests.Arm.WholeMore
import Tests.Arm.Single
import Tests.Arm.Days
import Tests.Arm.WithIO
import Tests.Arm.WithIOLoops
import Tests.Arm.Letters
import Tests.Arm.LettersLook
import Tests.Arm.Proofs
import Tests.Arm.Decided
import Tests.Arm.Unknown
import Tests.Arm.Widths
import Tests.Arm.Dividing
import Tests.Arm.Answers
import Tests.Arm.WhichWay
import Tests.Arm.Arrays
import Tests.Arm.ArrayLoops
import Tests.Arm.Texts
import Tests.Arm.Catching
import Tests.Arm.Handed
import Tests.Arm.Refs
import Tests.Arm.Fresh
import Tests.Arm.FreshMore
import Tests.Arm.FreshIO
import Tests.Arm.Ways
import Tests.Arm.Places
import Tests.Arm.Algebra
import Tests.Arm.Exprs

/-! Writes test cases for `compare_arm.py`: what our description of Arm says that one instruction does from a random state, and which instructions our decoder
sees in random words. `WrongArm.lean` has descriptions that are wrong on purpose, and for each of them there's a case where it shows. Then come the bytes of the compiled functions, each with how much of the stack it says that it needs, and of the C that some of them trust.
One case per line. -/

open LeanLean Arm Tests

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

def bits (n : Nat) : IO (BitVec n) := return BitVec.ofNat n (← below (2 ^ n))

/-- A register with an address in it, and often the stack pointer. -/
def address : IO Reg := do if ← oneIn 8 then return 31 else bits 5

/-- Every kind of instruction, with random registers and numbers. -/
def kinds : List (IO Instr) := [
  return .add (← bits 5) (← bits 5) (← bits 5), return .ret (← bits 5), return .mov (← bits 5) (← bits 16), return .strb (← bits 5) (← address) (← bits 12),
  return .ldrb (← bits 5) (← address) (← bits 12), return .movk (← bits 5) (← bits 16), return .sub (← bits 5) (← bits 5) (← bits 5), return .uxtb (← bits 5) (← bits 5),
  return .cmp (← bits 5) (← bits 5), return .b (← bits 26), return .bl (← bits 26), return .bne (← bits 19), return .bhs (← bits 19),
  return .str (← bits 5) (← address) (← bits 12), return .ldr (← bits 5) (← address) (← bits 12), return .subNum (← bits 5) (← bits 5) (← bits 12), return .addNum (← bits 5) (← bits 5) (← bits 12),
  return .cmpNum (← bits 5) (← bits 12), return .ubfm (← bits 5) (← bits 5) (← bits 6) (← bits 6),
  return .mul (← bits 5) (← bits 5) (← bits 5), return .udiv (← bits 5) (← bits 5) (← bits 5), return .msub (← bits 5) (← bits 5) (← bits 5) (← bits 5),
  return .and (← bits 5) (← bits 5) (← bits 5), return .orr (← bits 5) (← bits 5) (← bits 5), return .eor (← bits 5) (← bits 5) (← bits 5), return .mvn (← bits 5) (← bits 5),
  return .lsl (← bits 5) (← bits 5) (← bits 5), return .lsr (← bits 5) (← bits 5) (← bits 5)]

def name (r : Reg) (last := "xzr") : String := if r = 31 then last else s!"{last.take 1}{r.toNat}"
/-- For the instructions where number 31 is the stack pointer. -/
def orSp (r : Reg) : String := if r = 31 then "sp" else name r
def place (n : Reg) (i : Nat) : String := s!"[{orSp n}{if i = 0 then "" else s!", #{i}"}]"
/-- The way that LLVM writes it. -/
def spelled : Instr → String
  | .add d n m => s!"add {name d}, {name n}, {name m}"
  | .ret n => if n = 30 then "ret" else s!"ret {name n}"
  | .mov d v => s!"mov {name d}, #{v.toNat}"
  | .strb t n i => s!"strb {name t "wzr"}, {place n i.toNat}"
  | .ldrb t n i => s!"ldrb {name t "wzr"}, {place n i.toNat}"
  | .movk d v => s!"movk {name d}, #{v.toNat}, lsl #16"
  | .sub d n m => if n = 31 then s!"neg {name d}, {name m}" else s!"sub {name d}, {name n}, {name m}"
  | .uxtb d n => s!"uxtb {name d "wzr"}, {name n "wzr"}"
  | .cmp n m => s!"cmp {name n}, {name m}"
  | .b i => s!"b #{4 * i.toInt}"
  | .bl i => s!"bl #{4 * i.toInt}"
  | .bne i => s!"b.ne #{4 * i.toInt}"
  | .bhs i => s!"b.hs #{4 * i.toInt}"
  | .str t n i => s!"str {name t}, {place n (8 * i.toNat)}"
  | .ldr t n i => s!"ldr {name t}, {place n (8 * i.toNat)}"
  | .subNum d n i => s!"sub {orSp d}, {orSp n}, #{i.toNat}"
  | .addNum d n i => if i = 0 ∧ (d = 31 ∨ n = 31) then s!"mov {orSp d}, {orSp n}" else s!"add {orSp d}, {orSp n}, #{i.toNat}"
  | .cmpNum n i => s!"cmp {orSp n}, #{i.toNat}"
  | .ubfm d n r s =>
    let (r, s) := (r.toNat, s.toNat)
    let from_ := s!"{name d}, {name n}"
    if s = 63 then s!"lsr {from_}, #{r}" else if r = s + 1 then s!"lsl {from_}, #{63 - s}"
    else if r ≤ s then s!"ubfx {from_}, #{r}, #{s + 1 - r}" else s!"ubfiz {from_}, #{64 - r}, #{s + 1}"
  | .mul d n m => s!"mul {name d}, {name n}, {name m}"
  | .udiv d n m => s!"udiv {name d}, {name n}, {name m}"
  | .msub d n m a => if a = 31 then s!"mneg {name d}, {name n}, {name m}" else s!"msub {name d}, {name n}, {name m}, {name a}"
  | .and d n m => s!"and {name d}, {name n}, {name m}"
  | .orr d n m => if n = 31 then s!"mov {name d}, {name m}" else s!"orr {name d}, {name n}, {name m}"
  | .eor d n m => s!"eor {name d}, {name n}, {name m}"
  | .mvn d m => s!"mvn {name d}, {name m}"
  | .lsl d n m => s!"lsl {name d}, {name n}, {name m}"
  | .lsr d n m => s!"lsr {name d}, {name n}, {name m}"

def regs (xs : List Word) (r : Reg) : Word := xs[r.toNat]?.getD 0

/-- The script puts memory here, 64 kB of it, and every single instruction at a place of its own from `codePlace` on, with some room in between. A jump can go 128 MB back. -/
def dataPlace : Nat := 0x200000
def codePlace : Nat := 0x10000000

def core (c : Core) : String :=
  let f := c.flags
  numbers (c.pc.toNat :: c.sp.toNat :: [f.negative, f.zero, f.carry, f.over].map Bool.toNat ++ (List.range 31).map fun r => (c.x (BitVec.ofNat 5 r)).toNat)

/-- What's in memory where nobody put anything else. It looks different everywhere, and the script has the same. -/
def filled (a : Nat) : Nat := (a * a / 7 + 3 * a) % 251

/-- One case, the way the script reads it. First what's there before: the core, the boxes that it has written to, a place in memory, and what's there. Then what a description says: the core after the
instruction, the boxes that change, and all the boxes that the core has written to. Nothing at all means that there's no meaning. A description could be wrong about any box, so this looks at the ones
`around` some places. -/
def line (i : Instr) (c : Core) (m : Mem 64) (spot : Word) (there : List Nat) (around : List Word) (says : WrongArm.Says) : String :=
  let wrote (c : Core) := numbers ((around.filter c.wrote).map (·.toNat))
  let after := match says with
    | none => ";;"
    | some (c', m') => s!"{core c'};{numbers ((around.filter fun a => m' a != m a).flatMap fun (a : Word) => [a.toNat, (m' a).toNat])};{wrote c'}"
  s!"{spelled i};{i.encode.toNat};{core c};{wrote c};{spot.toNat};{numbers there};{after}"

/-- The mistakes that didn't show in any case so far. The second list has the kinds of instructions that came up, each with its own. -/
structure Hidden where
  special : List WrongArm.Wrong
  kinds   : Std.HashMap Nat (String × List (String × (WrongArm.Says → Core → Word → Option WrongArm.Says)))

def tryOne (hidden : IO.Ref Hidden) (i : Instr) (at_ : Nat) : IO Unit := do
  -- An instruction has to be at a multiple of 4. If it isn't, the chip has to refuse it.
  let at_ := at_ + (← do if ← oneIn 32 then pure (1 + (← below 3)) else pure 0)
  -- A `ret` needs an address that the chip and the emulator can go to: a multiple of 4, below 2^39.
  let mask : Word := if i matches .ret _ then 0x7ffffffffc else -1
  let mut xs ← (List.range 31).mapM fun _ => return (← number) &&& mask
  let mut sp ← number
  -- Without this, two numbers are hardly ever equal, or nearly.
  if ← oneIn 2 then
    let near := BitVec.ofNat 64 (← below 3) - 1
    match i with
      | .cmp n k => xs := xs.set n.toNat (xs[k.toNat]?.getD 0 + near)
      | .cmpNum n k => if n = 31 then sp := k.setWidth 64 + near else xs := xs.set n.toNat (k.setWidth 64 + near)
      | .udiv _ _ k => if ← oneIn 4 then xs := xs.set k.toNat 0
      | _ => pure ()
  -- A load or a store needs an address where there's memory. What's there at the start is random. The others get a place too, to see that they leave it alone.
  let far? : Option (Reg × Nat × Nat) := match i with
    | .strb _ n k | .ldrb _ n k => some (n, k.toNat, 1)
    | .str _ n k | .ldr _ n k => some (n, 8 * k.toNat, 8)
    | _ => none
  let from_ := dataPlace + 16 * (← below 0x400)
  let mut place := from_ + 8
  let mut there : List Nat := []
  if let some (n, k, size) := far? then
    -- From the stack pointer, only a multiple of 16 will do. In the other cases, the chip has to refuse it.
    let from_ := from_ + (← if n = 31 then do if ← oneIn 2 then pure 0 else if ← oneIn 4 then pure 8 else below 16 else below 16)
    if n = 31 then sp := BitVec.ofNat 64 from_ else xs := xs.set n.toNat (BitVec.ofNat 64 from_)
    place := from_ + k
    there ← (List.range size).mapM fun _ => below 256
  let spot := BitVec.ofNat 64 place
  let bit := oneIn 2
  -- The core has written to one box already. If that's one of the instruction's own, it can't run it.
  let old := BitVec.ofNat 64 (← do if ← oneIn 16 then pure (at_ + (← below 4)) else pure (place + (← below 24) - 8))
  let x := xs.toArray
  let c : Core := ⟨fun r => x[r.toNat]?.getD 0, sp, ⟨← bit, ← bit, ← bit, ← bit⟩, BitVec.ofNat 64 at_, fun a => a = old⟩
  let m : Mem 64 := fun a => if at_ ≤ a.toNat ∧ a.toNat < at_ + 4 then i.bytes[a.toNat - at_]?.getD 0 else BitVec.ofNat 8 (there[(a - spot).toNat]?.getD (filled a.toNat))
  let says : WrongArm.Says := (chip.step (c, m)).map (·.1)
  let near (a : Word) (n : Nat) : List Word := (List.range (n + 8)).map fun k => a + BitVec.ofNat 64 k - 8
  let further ← if ← oneIn 4 then pure (near sp 8 ++ near c.pc 8 ++ near (c.x (← bits 5)) 8 ++ near (c.x (← bits 5)) 8) else pure []
  let around := old :: near spot 16 ++ further
  let ours := line i c m spot there around says
  IO.println s!"step;{ours}"
  -- Which of the mistakes show here?
  let h ← hidden.get
  let mut still := []
  for w in h.special do
    match w.says says c m i with
    | some wrong =>
      let theirs := line i c m spot there around wrong
      if theirs = ours then still := w :: still else IO.println s!"wrong;{w.what};{theirs}"
    | none => still := w :: still
  let (kind, left) := h.kinds.getD i.ctorIdx ((((toString (repr i)).splitOn " ").head!.splitOn ".").getLast!, WrongArm.anyKind.filter fun w => w.1 ∉ WrongArm.never i)
  let mut left' := []
  for w in left do
    match w.2 says c spot with
    | some wrong =>
      let theirs := line i c m spot there around wrong
      if theirs = ours then left' := w :: left' else IO.println s!"wrong;{kind}: {w.1};{theirs}"
    | none => left' := w :: left'
  hidden.set ⟨still.reverse, h.kinds.insert i.ctorIdx (kind, left'.reverse)⟩

def claims : List (Lean.Name × (List Nat → Nat)) := all_claims

def main : IO Unit := do
  IO.setRandSeed 1
  let hidden ← IO.mkRef ⟨WrongArm.special, {}⟩
  let mut at_ := codePlace
  for _ in [0:400] do
    for kind in kinds do
      tryOne hidden (← kind) at_
      at_ := at_ + 8
  let h ← hidden.get
  let left := h.special.map (·.what) ++ h.kinds.toList.flatMap fun (_, kind, ws) => ws.map fun w => s!"{kind}: {w.1}"
  unless left.isEmpty do throw (.userError s!"No case shows what's wrong with these descriptions: {left}")
  for _ in [0:60] do
    for kind in kinds do
      let w := (← kind).encode
      for bit in [0:32] do
        let w := w ^^^ (1#32 <<< bit)
        IO.println s!"word;{w.toNat};{((Instr.decode w).map spelled).getD ""}"
  for (name, f, bytes) in [("double", ``double, double.arm.code), ("quadruple", ``quadruple, quadruple.arm.code), ("plusTen", ``plusTen, plusTen.arm.code),
      ("plusMany", ``Tests.Arm.plusMany, Tests.Arm.plusMany.arm.code), ("good", ``good, good.arm.code), ("four", ``four, four.arm.code), ("same", ``same, same.arm.code),
      ("raise", ``Flag.raise, Flag.raise.arm.code), ("first", ``first, first.arm.code), ("sumOfThree", ``sumOfThree, sumOfThree.arm.code),
      ("lengthOf", ``lengthOf, lengthOf.arm.code), ("lendsThenWrites", ``lendsThenWrites, lendsThenWrites.arm.code), ("swapTwo", ``swapTwo, swapTwo.arm.code),
      ("countUp", ``countUp, countUp.arm.code), ("isRaised", ``Flag.isRaised, Flag.isRaised.arm.code), ("tripled", ``tripled, tripled.arm.code),
      ("nineTimes", ``nineTimes, nineTimes.arm.code), ("thirteenTimes", ``thirteenTimes, thirteenTimes.arm.code),
      ("eightyOneTimes", ``eightyOneTimes, eightyOneTimes.arm.code), ("lendsInBetween", ``lendsInBetween, lendsInBetween.arm.code),
      ("lendsItOn", ``lendsItOn, lendsItOn.arm.code), ("polynomial", ``polynomial, polynomial.arm.code),
      ("stamp", ``stamp, stamp.arm.code), ("square", ``square, square.arm.code), ("checksum", ``checksum, checksum.arm.code),
      ("addThree", ``addThree, addThree.arm.code), ("copyByte", ``copyByte, copyByte.arm.code), ("sixNumbers", ``sixNumbers, sixNumbers.arm.code),
      ("turnsThemAround", ``turnsThemAround, turnsThemAround.arm.code), ("larger", ``larger, larger.arm.code), ("inOrder", ``inOrder, inOrder.arm.code),
      ("describe", ``describe, describe.arm.code), ("isLetter", ``isLetter, isLetter.arm.code), ("byteOr", ``byteOr, byteOr.arm.code), ("maybe", ``maybe, maybe.arm.code),
      ("chooseThenWrite", ``chooseThenWrite, chooseThenWrite.arm.code), ("gcd", ``gcd, gcd.arm.code), ("total", ``total, total.arm.code), ("equal", ``equal, equal.arm.code),
      ("fill", ``fill, fill.arm.code), ("countDown", ``countDown, countDown.arm.code), ("sumTo", ``sumTo, sumTo.arm.code), ("fib", ``fib, fib.arm.code),
      ("sumBoth", ``sumBoth, sumBoth.arm.code), ("totalFor", ``totalFor, totalFor.arm.code), ("firstFew", ``firstFew, firstFew.arm.code),
      ("countFirst", ``countFirst, countFirst.arm.code), ("fillFor", ``fillFor, fillFor.arm.code), ("checksumToo", ``checksumToo, checksumToo.arm.code),
      ("product", ``product, product.arm.code), ("lowByte", ``lowByte, lowByte.arm.code), ("lowTwo", ``lowTwo, lowTwo.arm.code), ("lowFour", ``lowFour, lowFour.arm.code), ("atMost64", ``atMost64, atMost64.arm.code), ("nextByte", ``nextByte, nextByte.arm.code), ("withSign", ``withSign, withSign.arm.code), ("lowOnes", ``lowOnes, lowOnes.arm.code), ("smallOnes", ``smallOnes, smallOnes.arm.code), ("factorial", ``factorial, factorial.arm.code), ("dots", ``dots, dots.arm.code), ("dotted", ``dotted, dotted.arm.code),
      ("addEight", ``addEight, addEight.arm.code), ("byteAt", ``byteAt, byteAt.arm.code), ("minusEach", ``Tests.Arm.minusEach, Tests.Arm.minusEach.arm.code),
      ("callsWithEight", ``Tests.Arm.callsWithEight, Tests.Arm.callsWithEight.arm.code),
      ("tenth", ``Tests.tenth, Tests.tenth.arm.code), ("eighths", ``Tests.eighths, Tests.eighths.arm.code), ("bigNumber", ``Tests.bigNumber, Tests.bigNumber.arm.code), ("nearEdges", ``Tests.nearEdges, Tests.nearEdges.arm.code), ("nearEdgesDown", ``Tests.nearEdgesDown, Tests.nearEdgesDown.arm.code), ("masks", ``Tests.masks, Tests.masks.arm.code), ("orThem", ``Tests.orThem, Tests.orThem.arm.code), ("moves", ``Tests.moves, Tests.moves.arm.code), ("between", ``Tests.between, Tests.between.arm.code),
      ("triple", ``triple, triple.arm.code), ("area", ``area, area.arm.code), ("divide", ``Tests.divide, Tests.divide.arm.code), ("average", ``average, average.arm.code), ("roundUp", ``roundUp, roundUp.arm.code), ("euclid", ``euclid, euclid.arm.code), ("digits", ``digits, digits.arm.code), ("power", ``power, power.arm.code), ("blend", ``blend, blend.arm.code), ("rotate", ``rotate, rotate.arm.code), ("ones", ``ones, ones.arm.code), ("twoBytes", ``twoBytes, twoBytes.arm.code), ("fnv", ``fnv, fnv.arm.code), ("bytes", ``Tests.bytes, Tests.bytes.arm.code), ("hexDigit", ``hexDigit, hexDigit.arm.code), ("shiftRight", ``Tests.shiftRight, Tests.shiftRight.arm.code), ("shiftBoth", ``shiftBoth, shiftBoth.arm.code), ("natBits", ``Tests.natBits, Tests.natBits.arm.code), ("twice", ``Tests.Making.twice, Tests.Making.twice.arm.code), ("commonOf", ``Tests.Making.commonOf, Tests.Making.commonOf.arm.code), ("natMix", ``natMix, natMix.arm.code),
      ("exactChange", ``exactChange, exactChange.arm.code), ("twiceIfSmall", ``twiceIfSmall, twiceIfSmall.arm.code), ("discount", ``discount, discount.arm.code), ("quarterOf", ``quarterOf, quarterOf.arm.code), ("percentAtMost", ``percentAtMost, percentAtMost.arm.code), ("upTo", ``upTo, upTo.arm.code), ("itemAt", ``itemAt, itemAt.arm.code)] do
    IO.println s!"code;{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  for (name, f, bytes) in codes_of Tests.Named do
    IO.println s!"code;Named.{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  for (name, f, bytes) in codes_of Tests.FromLean do
    IO.println s!"code;FromLean.{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  -- The heap, and the functions that ask it for memory.
  for (name, f, bytes) in [("make", ``Heap.make, Heap.make.arm.code), ("new", ``Heap.new, Heap.new.arm.code), ("back", ``Heap.back, Heap.back.arm.code), ("copy", ``Tests.copy, Tests.copy.arm.code),
      ("twoBlocks", ``twoBlocks, twoBlocks.arm.code), ("orSmaller", ``orSmaller, orSmaller.arm.code), ("twoCopies", ``twoCopies, twoCopies.arm.code), ("many", ``many, many.arm.code),
      ("deep", ``Tests.deep, Tests.deep.arm.code), ("grow", ``grow, grow.arm.code), ("replace", ``replace, replace.arm.code), ("atMost", ``atMost, atMost.arm.code),
      ("isThereRoom", ``isThereRoom, isThereRoom.arm.code), ("sizeOnly", ``sizeOnly, sizeOnly.arm.code), ("justSayNo", ``justSayNo, justSayNo.arm.code),
      ("readThenFree", ``readThenFree, readThenFree.arm.code)] do
    IO.println s!"heap;{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  -- Functions that look at lists and at types of their own.
  for (name, f, bytes) in codes_of Tests.Values do
    IO.println s!"value;Values.{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  -- Functions that look at arrays, bytes and strings.
  for (name, f, bytes) in codes_of Tests.Rows do
    IO.println s!"row;Rows.{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  -- Functions that make new values.
  for (name, f, bytes) in codes_of Tests.Making do
    IO.println s!"make;{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  -- A whole part of Lean itself, and formulas to try it on. The answers come from the same function when Lean compiles it.
  IO.println s!"algebra;Expr.toPoly;{← stacks claims ``Lean.Grind.CommRing.Expr.toPoly `arm};{numbers (Lean.Grind.CommRing.Expr.toPoly.arm.code.map (·.toNat))}"
  for e in ← Algebra.formulas do IO.println s!"formula;{Algebra.sayFormula e};{Algebra.sayPoly e.toPoly}"
  -- Functions that look into Lean's own names, levels and expressions, and values from Lean to try them on, with Lean's own answers.
  for (name, f, code) in [("Expr.isHaveEx", ``Lean.Expr.isHaveEx, Lean.Expr.isHaveEx.arm.code), ("Expr.getAppFn", ``Lean.Expr.getAppFn, Lean.Expr.getAppFn.arm.code), ("Expr.getAppNumArgs", ``Lean.Expr.getAppNumArgs, Lean.Expr.getAppNumArgs.arm.code), ("Expr.hasMVar", ``Lean.Expr.hasMVar, Lean.Expr.hasMVar.arm.code), ("Expr.looseBVarRange", ``Lean.Expr.looseBVarRange, Lean.Expr.looseBVarRange.arm.code),
      ("Expr.getNumHeadForalls", ``Lean.Expr.getNumHeadForalls, Lean.Expr.getNumHeadForalls.arm.code), ("Expr.isConstOf", ``Lean.Expr.isConstOf, Lean.Expr.isConstOf.arm.code), ("Name.getPrefix", ``Lean.Name.getPrefix, Lean.Name.getPrefix.arm.code), ("Name.isAnonymous", ``Lean.Name.isAnonymous, Lean.Name.isAnonymous.arm.code), ("Level.isNeverZero", ``Lean.Level.isNeverZero, Lean.Level.isNeverZero.arm.code),
      ("Exprs.isHave", ``Exprs.isHave, Exprs.isHave.arm.code), ("Exprs.hasFVar", ``Exprs.hasFVar, Exprs.hasFVar.arm.code), ("Exprs.bothData", ``Exprs.bothData, Exprs.bothData.arm.code), ("Exprs.hashOf", ``Exprs.hashOf, Exprs.hashOf.arm.code), ("Exprs.ups", ``Exprs.ups, Exprs.ups.arm.code),
      ("Exprs.hashes", ``Exprs.hashes, Exprs.hashes.arm.code), ("Exprs.remember", ``Exprs.remember, Exprs.remember.arm.code), ("Exprs.firstWith", ``Exprs.firstWith, Exprs.firstWith.arm.code)] do
    IO.println s!"own;{name};{← stacks claims f `arm};{numbers (code.map (·.toNat))}"
  for line in ← Exprs.lines do IO.println line
  -- Functions that work with references.
  for (name, f, bytes) in codes_of Tests.Refs do
    IO.println s!"refs;Refs.{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  -- Functions that get another function, and the ones to hand over. The stack is what they need if a call of what they get needs as much as the greediest of those.
  for (name, f, bytes) in codes_of Tests.Handed do
    IO.println s!"hand;Handed.{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))}"
  -- Functions that make new ones: their own code, and the code of those. The first line is the code that calls a function by its word.
  IO.println s!"new;Fresh.call;0;{numbers (Arm.handed.map (·.toNat))};"
  for ((name, f, bytes), block) in (codes_of Tests.Fresh).zip (blocks_of Tests.Fresh) do
    IO.println s!"new;Fresh.{name};{← stacks claims f `arm};{numbers (bytes.map (·.toNat))};{numbers (block.map (·.toNat))}"
  -- If something goes wrong above, this is missing, and the script stops.
  IO.println "end"
