import LeanLean
import Tests.Claims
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
import Tests.Arm.Algebra
import Tests.Arm.Exprs

/-! Writes test cases for `compare_arm.py`: what our description of Arm says that one instruction does from a random state, and which instructions our decoder
sees in random words. Then come the bytes of the compiled functions, each with how much of the stack it says that it needs, and of the C that some of them trust.
One case per line. -/

open LeanLean Arm Tests

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

def bits (n : Nat) : IO (BitVec n) := return BitVec.ofNat n (← below (2 ^ n))

/-- Every kind of instruction, with random registers and numbers. -/
def kinds : List (IO Instr) := [
  return .add (← bits 5) (← bits 5) (← bits 5), return .ret (← bits 5), return .mov (← bits 5) (← bits 16), return .strb (← bits 5) (← bits 5) (← bits 12),
  return .ldrb (← bits 5) (← bits 5) (← bits 12), return .movk (← bits 5) (← bits 16), return .sub (← bits 5) (← bits 5) (← bits 5), return .uxtb (← bits 5) (← bits 5),
  return .cmp (← bits 5) (← bits 5), return .b (← bits 26), return .bl (← bits 26), return .bne (← bits 19), return .bhs (← bits 19),
  return .str (← bits 5) (← bits 5) (← bits 12), return .ldr (← bits 5) (← bits 5) (← bits 12), return .subNum (← bits 5) (← bits 5) (← bits 12), return .addNum (← bits 5) (← bits 5) (← bits 12),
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

/-- The script puts memory here, 64 kB of it, and every single instruction at a place of its own from `codePlace` on. A jump can go 128 MB back. -/
def dataPlace : Nat := 0x200000
def codePlace : Nat := 0x10000000

def core (c : Core) : String :=
  let f := c.flags
  numbers (c.pc.toNat :: c.sp.toNat :: [f.negative, f.zero, f.carry, f.over].map Bool.toNat ++ (List.range 31).map fun r => (c.x (BitVec.ofNat 5 r)).toNat)

def tryOne (i : Instr) (at_ : Nat) : IO Unit := do
  -- A `ret` needs an address that the chip and the emulator can go to: a multiple of 4, below 2^39.
  let mask : Word := if i matches .ret _ then 0x7ffffffffc else -1
  let mut xs ← (List.range 31).mapM fun _ => return (← number) &&& mask
  if let .cmp n m := i then if (← below 4) = 0 then xs := xs.set n.toNat (xs[m.toNat]?.getD 0)
  let mut sp ← number
  -- A load or a store needs an address where there's memory. What's there at the start is random.
  let far? : Option (Reg × Nat × Nat) := match i with
    | .strb _ n k | .ldrb _ n k => some (n, k.toNat, 1)
    | .str _ n k | .ldr _ n k => some (n, 8 * k.toNat, 8)
    | _ => none
  let mut spot := 0
  let mut there : List Nat := []
  if let some (n, k, size) := far? then
    let from_ := dataPlace + (← below 0x4000)
    -- From the stack pointer, only a multiple of 16 will do.
    if n = 31 then sp := BitVec.ofNat 64 (from_ / 16 * 16) else xs := xs.set n.toNat (BitVec.ofNat 64 from_)
    spot := (if n = 31 then from_ / 16 * 16 else from_) + k
    there ← (List.range size).mapM fun _ => below 256
  let bit := return (← below 2) = 0
  let c : Core := ⟨regs xs, sp, ⟨← bit, ← bit, ← bit, ← bit⟩, BitVec.ofNat 64 at_, fun _ => false⟩
  let m : Mem 64 := fun a => if at_ ≤ a.toNat ∧ a.toNat < at_ + 4 then i.bytes[a.toNat - at_]?.getD 0 else BitVec.ofNat 8 (there[(a - BitVec.ofNat 64 spot).toNat]?.getD 0xcc)
  let some ((c', m'), _) := chip.step (c, m) | throw (.userError s!"stuck: {repr i}")
  if far?.any (·.1 = 31) ∧ (chip.step ({ c with sp := sp + 8 }, m)).isSome then throw (.userError s!"not stuck: {repr i}")
  let after := (List.range there.length).map fun k => (m' (BitVec.ofNat 64 (spot + k))).toNat
  IO.println s!"step;{spelled i};{i.encode.toNat};{core c};{core c'};{spot};{numbers there};{numbers after}"

def claims : List (Lean.Name × (List Nat → Nat)) := all_claims

def main : IO Unit := do
  IO.setRandSeed 1
  let mut at_ := codePlace
  for _ in [0:400] do
    for kind in kinds do
      tryOne (← kind) at_
      at_ := at_ + 4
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
