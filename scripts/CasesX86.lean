import Tests.X86.Choices
import Tests.X86.New
import Tests.X86.Numbers
import Tests.X86.Values
import Tests.X86.Rows
import Tests.X86.Rules
import Tests.X86.Making
import Tests.X86.Named
import Tests.X86.FromLean
import Tests.X86.MakingMore
import Tests.X86.MakingSmall
import Tests.X86.MakingCalls
import Tests.X86.AnySize
import Tests.X86.AnySizeMore
import Tests.X86.Whole
import Tests.X86.WholeMore
import Tests.X86.Single
import Tests.X86.Days
import Tests.X86.WithIO
import Tests.X86.WithIOLoops
import Tests.X86.Letters
import Tests.X86.LettersLook
import Tests.X86.Proofs
import Tests.X86.Decided
import Tests.X86.Unknown
import Tests.X86.Widths
import Tests.X86.Dividing
import Tests.X86.Answers
import Tests.X86.WhichWay
import Tests.X86.Arrays
import Tests.X86.ArrayLoops
import Tests.X86.Texts
import Tests.X86.Catching
import Tests.X86.Handed
import Tests.X86.Refs
import Tests.X86.Fresh
import Tests.X86.FreshMore
import Tests.X86.FreshIO
import Tests.X86.Ways
import Tests.X86.Algebra
import Tests.X86.Exprs
import Tests.Claims

/-! Writes test cases for `compare_x86.py`: what our description of x86-64 says that one instruction does from a random state. Every
instruction is there with every choice of registers. Then come the bytes of the compiled functions, each with how much of the stack it says that
it needs, and of the C that some of them trust. One case per line. -/

open LeanLean X86 Tests Tests.X86

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- The script puts a page of memory at each of these places, and nothing right after it. -/
def codePages : List Nat := [0x10000, 0xfffff000, 0x700000000000]
def dataPages : List Nat := [0x20000, 0xffffb000, 0x710000000000]

/-- Room for `n` bytes, often right up against the end of a page. -/
def room (pages : List Nat) (n : Nat) : IO Word := do
  let at_ ← if (← below 2) = 0 then pure (4096 - n) else below (4097 - n)
  return BitVec.ofNat 64 (pages[← below pages.length]! + at_)

/-- A 2 stands for a flag that nobody knows anything about. -/
def flags (f : Flags) : List Nat := [f.carry, f.parity, f.half, f.zero, f.sign, f.over].map fun f => f.elim 2 Bool.toNat
def core (c : Core) : String := numbers (c.pc.toNat :: flags c.flags ++ (List.range 16).map fun q => (c.r (BitVec.ofNat 4 q)).toNat)

def name (q : Reg) : String := #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"][q.toNat]!
def name32 (q : Reg) : String := #["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi", "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"][q.toNat]!
def name8 (q : Reg) : String := #["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil", "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"][q.toNat]!
def place (b : Reg) (i : BitVec 32) (much := "byte") : String :=
  s!"{much} ptr [{name b}{if i = 0 then "" else if i.toInt < 0 then s!" - {-i.toInt}" else s!" + {i.toInt}"}]"
/-- The way that everybody else writes it. -/
def spelled : Instr → String
  | .mov d s => s!"mov {name d}, {name s}"
  | .num d v => s!"mov {name32 d}, {v.toNat}"
  | .add d s => s!"add {name d}, {name s}"
  | .load d b i => s!"movzx {name32 d}, {place b i}"
  | .store b i s => s!"mov {place b i}, {name8 s}"
  | .ret => "ret"
  | .push s => s!"push {name s}"
  | .pop d => s!"pop {name d}"
  | .call i => s!"call {i.toInt}"
  | .sub d s => s!"sub {name d}, {name s}"
  | .low d s => s!"movzx {name32 d}, {name8 s}"
  | .cmp a b => s!"cmp {name a}, {name b}"
  | .jmp i => s!"jmp {i.toInt}"
  | .jne i => s!"jne {i.toInt}"
  | .jae i => s!"jae {i.toInt}"
  | .loadWord d b i => s!"mov {name d}, {place b i "qword"}"
  | .storeWord b i s => s!"mov {place b i "qword"}, {name s}"
  | .mul d s => s!"imul {name d}, {name s}"
  | .div s => s!"div {name s}"
  | .and d s => s!"and {name d}, {name s}"
  | .or d s => s!"or {name d}, {name s}"
  | .xor d s => s!"xor {name d}, {name s}"
  | .not d => s!"not {name d}"
  | .shl d => s!"shl {name d}, cl"
  | .shr d => s!"shr {name d}, cl"
  | .movne d s => s!"cmovne {name d}, {name s}"
  | .addNum d v => s!"add {name d}, {v.toInt}"
  | .subNum d v => s!"sub {name d}, {v.toInt}"
  | .andNum d v => s!"and {name d}, {v.toInt}"
  | .orNum d v => s!"or {name d}, {v.toInt}"
  | .cmpNum a v => s!"cmp {name a}, {v.toInt}"
  | .shlNum d n => s!"shl {name d}, {n.toNat}"
  | .shrNum d n => s!"shr {name d}, {n.toNat}"
  | .low32 d s => s!"mov {name32 d}, {name32 s}"
  | .jmpReg s => s!"jmp {name s}"

def claims : List (Lean.Name × (List Nat → Nat)) := all_claims

def tryOne (i : Instr) : IO Unit := do
  let regs ← (List.range 16).mapM fun _ => number
  let pc ← room codePages i.bytes.length
  -- What has to be in memory, and where: one byte or eight for a load, eight for the stack.
  let (regs, spot, there) ← match i with
    | .load _ b k | .store b k _ => do
      let a ← room dataPages 1
      pure (regs.set b.toNat (a - k.signExtend 64), a, [← below 256])
    | .loadWord _ b k | .storeWord b k _ => do
      let a ← room dataPages 8
      pure (regs.set b.toNat (a - k.signExtend 64), a, ← (List.range 8).mapM fun _ => below 256)
    | .ret => do
      let a ← room dataPages 8
      -- An address that a program may jump to.
      let back ← below (2 ^ 47)
      pure (regs.set 4 a, a, (List.range 8).map fun k => back / 256 ^ k % 256)
    | .pop _ => do
      let a ← room dataPages 8
      pure (regs.set 4 a, a, ← (List.range 8).mapM fun _ => below 256)
    | .push _ | .call _ => do
      let a ← room dataPages 8
      pure (regs.set 4 (a + 8), a, ← (List.range 8).mapM fun _ => below 256)
    | .div s =>
      -- The chip only does this if the answer fits in one register, so if `rdx` is below the number that it divides by.
      let regs := if regs[s.toNat]! = 0 then regs.set s.toNat 1 else regs
      pure (regs.set 2 (regs[2]! % regs[s.toNat]!), 0, [])
    | .jmpReg s => pure (regs.set s.toNat (← below (2 ^ 47)), 0, [])
    | _ => pure (regs, 0, [])
  let bit := return some ((← below 2) = 0)
  let c : Core := ⟨fun q => regs[q.toNat]!, pc, ⟨← bit, ← bit, ← bit, ← bit, ← bit, ← bit⟩, fun _ => false⟩
  let m : Mem 64 := fun a =>
    if (a - pc).toNat < i.bytes.length then i.bytes[(a - pc).toNat]! else BitVec.ofNat 8 (there[(a - spot).toNat]?.getD 0xcc)
  let some ((c', m'), _) := chip.step (c, m) | throw (.userError s!"stuck: {repr i}")
  let after := (List.range there.length).map fun k => (m' (spot + BitVec.ofNat 64 k)).toNat
  IO.println s!"step;{spelled i};{numbers (i.bytes.map (·.toNat))};{core c};{core c'};{spot.toNat};{numbers there};{numbers after}"

def main : IO Unit := do
  IO.setRandSeed 1
  let regs := (List.range 16).map (BitVec.ofNat 4)
  let far : IO (BitVec 32) := do
    match ← below 3 with
    | 0 => return BitVec.ofNat 32 (← below (2 ^ 32))
    | 1 => return BitVec.ofNat 32 (← below 5000)
    | _ => return - BitVec.ofNat 32 (← below 5000)
  for _ in [0:6] do
    for a in regs do
      for _ in [0:16] do tryOne (.num a (← far))
      for b in regs do
        tryOne (.mov a b)
        for _ in [0:4] do
          tryOne (.add a b)
          tryOne (.sub a b)
          tryOne (.cmp a b)
        tryOne (.low a b)
        tryOne (.load a b (← far))
        tryOne (.store a (← far) b)
        tryOne (.loadWord a b (← far))
        tryOne (.storeWord a (← far) b)
        for _ in [0:2] do
          tryOne (.mul a b)
          tryOne (.and a b)
          tryOne (.or a b)
          tryOne (.xor a b)
          tryOne (.movne a b)
          tryOne (.low32 a b)
      for _ in [0:4] do
        tryOne (.push a)
        tryOne (.pop a)
      tryOne (.not a)
      for _ in [0:4] do tryOne (.jmpReg a)
      for _ in [0:16] do
        unless a = rdx do tryOne (.div a)
        tryOne (.shl a)
        tryOne (.shr a)
        tryOne (.shlNum a (BitVec.ofNat 6 (← below 64)))
        tryOne (.shrNum a (BitVec.ofNat 6 (← below 64)))
        for _ in [0:4] do
          tryOne (.addNum a (← far))
          tryOne (.subNum a (← far))
          tryOne (.andNum a (← far))
          tryOne (.orNum a (← far))
          tryOne (.cmpNum a (← far))
    for _ in [0:200] do
      tryOne .ret
      tryOne (.call (← far))
      tryOne (.jmp (← far))
      for _ in [0:2] do
        tryOne (.jne (← far))
        tryOne (.jae (← far))
  for (name, f, code) in [("double", ``double, double.code), ("quadruple", ``quadruple, quadruple.code), ("plusTen", ``plusTen, plusTen.code),
      ("plusMany", ``plusMany, plusMany.code), ("good", ``good, good.code), ("four", ``four, four.code), ("same", ``same, same.code),
      ("raise", ``Flag.raise, Flag.raise.code), ("first", ``first, first.code), ("sumOfThree", ``sumOfThree, sumOfThree.code),
      ("lengthOf", ``lengthOf, lengthOf.code), ("lendsThenWrites", ``lendsThenWrites, lendsThenWrites.code), ("swapTwo", ``swapTwo, swapTwo.code),
      ("countUp", ``countUp, countUp.code), ("isRaised", ``Flag.isRaised, Flag.isRaised.code), ("tripled", ``tripled, tripled.code),
      ("nineTimes", ``nineTimes, nineTimes.code), ("thirteenTimes", ``thirteenTimes, thirteenTimes.code),
      ("eightyOneTimes", ``eightyOneTimes, eightyOneTimes.code), ("lendsInBetween", ``lendsInBetween, lendsInBetween.code),
      ("lendsItOn", ``lendsItOn, lendsItOn.code), ("polynomial", ``polynomial, polynomial.code), ("polynomialTwice", ``polynomialTwice, polynomialTwice.code),
      ("stamp", ``stamp, stamp.code), ("square", ``square, square.code), ("checksum", ``checksum, checksum.code),
      ("addThree", ``addThree, addThree.code), ("copyByte", ``copyByte, copyByte.code), ("sixNumbers", ``sixNumbers, sixNumbers.code),
      ("turnsThemAround", ``turnsThemAround, turnsThemAround.code), ("larger", ``larger, larger.code), ("inOrder", ``inOrder, inOrder.code),
      ("describe", ``describe, describe.code), ("isLetter", ``isLetter, isLetter.code), ("byteOr", ``byteOr, byteOr.code), ("maybe", ``maybe, maybe.code),
      ("chooseThenWrite", ``chooseThenWrite, chooseThenWrite.code), ("gcd", ``gcd, gcd.code), ("total", ``total, total.code), ("equal", ``equal, equal.code),
      ("fill", ``fill, fill.code), ("countDown", ``countDown, countDown.code), ("sumTo", ``sumTo, sumTo.code), ("fib", ``fib, fib.code),
      ("sumBoth", ``sumBoth, sumBoth.code), ("totalFor", ``totalFor, totalFor.code), ("firstFew", ``firstFew, firstFew.code),
      ("countFirst", ``countFirst, countFirst.code), ("fillFor", ``fillFor, fillFor.code), ("checksumToo", ``checksumToo, checksumToo.code),
      ("product", ``product, product.code), ("lowByte", ``lowByte, lowByte.code), ("lowTwo", ``lowTwo, lowTwo.code), ("lowFour", ``lowFour, lowFour.code), ("atMost64", ``atMost64, atMost64.code), ("nextByte", ``nextByte, nextByte.code), ("withSign", ``withSign, withSign.code), ("lowOnes", ``lowOnes, lowOnes.code), ("smallOnes", ``smallOnes, smallOnes.code), ("factorial", ``factorial, factorial.code), ("dots", ``dots, dots.code), ("dotted", ``dotted, dotted.code),
      ("tenth", ``Tests.tenth, Tests.tenth.code), ("eighths", ``Tests.eighths, Tests.eighths.code), ("bigNumber", ``Tests.bigNumber, Tests.bigNumber.code), ("nearEdges", ``Tests.nearEdges, Tests.nearEdges.code), ("nearEdgesDown", ``Tests.nearEdgesDown, Tests.nearEdgesDown.code), ("masks", ``Tests.masks, Tests.masks.code), ("orThem", ``Tests.orThem, Tests.orThem.code), ("moves", ``Tests.moves, Tests.moves.code), ("between", ``Tests.between, Tests.between.code),
      ("triple", ``triple, triple.code), ("area", ``area, area.code), ("divide", ``Tests.divide, Tests.divide.code), ("average", ``average, average.code), ("roundUp", ``roundUp, roundUp.code), ("euclid", ``euclid, euclid.code), ("digits", ``digits, digits.code), ("power", ``power, power.code), ("blend", ``blend, blend.code), ("rotate", ``rotate, rotate.code), ("ones", ``ones, ones.code), ("twoBytes", ``twoBytes, twoBytes.code), ("fnv", ``fnv, fnv.code), ("bytes", ``Tests.bytes, Tests.bytes.code), ("hexDigit", ``hexDigit, hexDigit.code), ("shiftRight", ``shiftRight, shiftRight.code), ("shiftBoth", ``shiftBoth, shiftBoth.code), ("natBits", ``Tests.natBits, Tests.natBits.code), ("twice", ``Tests.Making.twice, Tests.Making.twice.code), ("commonOf", ``Tests.Making.commonOf, Tests.Making.commonOf.code), ("natMix", ``natMix, natMix.code),
      ("exactChange", ``exactChange, exactChange.code), ("twiceIfSmall", ``twiceIfSmall, twiceIfSmall.code), ("discount", ``discount, discount.code), ("quarterOf", ``quarterOf, quarterOf.code), ("percentAtMost", ``percentAtMost, percentAtMost.code), ("upTo", ``upTo, upTo.code), ("itemAt", ``itemAt, itemAt.code)] do
    IO.println s!"code;{name};{← stacks claims f};{numbers (code.map (·.toNat))}"
  for (name, f, bytes) in codes_of Tests.Named do
    IO.println s!"code;Named.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  for (name, f, bytes) in codes_of Tests.FromLean do
    IO.println s!"code;FromLean.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- The heap, and the functions that ask it for memory.
  for (name, f, code) in [("make", ``Heap.make, Heap.make.code), ("new", ``Heap.new, Heap.new.code), ("back", ``Heap.back, Heap.back.code), ("copy", ``Tests.copy, Tests.copy.code),
      ("twoBlocks", ``twoBlocks, twoBlocks.code), ("orSmaller", ``orSmaller, orSmaller.code), ("twoCopies", ``twoCopies, twoCopies.code), ("many", ``many, many.code),
      ("deep", ``Tests.deep, Tests.deep.code), ("grow", ``grow, grow.code), ("replace", ``replace, replace.code), ("atMost", ``atMost, atMost.code),
      ("isThereRoom", ``isThereRoom, isThereRoom.code), ("sizeOnly", ``sizeOnly, sizeOnly.code), ("justSayNo", ``justSayNo, justSayNo.code),
      ("readThenFree", ``readThenFree, readThenFree.code)] do
    IO.println s!"heap;{name};{← stacks claims f};{numbers (code.map (·.toNat))}"
  -- Functions that look at lists and at types of their own.
  for (name, f, bytes) in codes_of Tests.Values do
    IO.println s!"value;Values.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- Functions that look at arrays, bytes and strings.
  for (name, f, bytes) in codes_of Tests.Rows do
    IO.println s!"row;Rows.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- Functions that make new values.
  for (name, f, bytes) in codes_of Tests.Making do
    IO.println s!"make;{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- A whole part of Lean itself, and formulas to try it on. The answers come from the same function when Lean compiles it.
  IO.println s!"algebra;Expr.toPoly;{← stacks claims ``Lean.Grind.CommRing.Expr.toPoly};{numbers (Lean.Grind.CommRing.Expr.toPoly.code.map (·.toNat))}"
  for e in ← Algebra.formulas do IO.println s!"formula;{Algebra.sayFormula e};{Algebra.sayPoly e.toPoly}"
  -- Functions that look into Lean's own names, levels and expressions, and values from Lean to try them on, with Lean's own answers.
  for (name, f, code) in [("Expr.isHaveEx", ``Lean.Expr.isHaveEx, Lean.Expr.isHaveEx.code), ("Expr.getAppFn", ``Lean.Expr.getAppFn, Lean.Expr.getAppFn.code), ("Expr.getAppNumArgs", ``Lean.Expr.getAppNumArgs, Lean.Expr.getAppNumArgs.code), ("Expr.hasMVar", ``Lean.Expr.hasMVar, Lean.Expr.hasMVar.code), ("Expr.looseBVarRange", ``Lean.Expr.looseBVarRange, Lean.Expr.looseBVarRange.code),
      ("Expr.getNumHeadForalls", ``Lean.Expr.getNumHeadForalls, Lean.Expr.getNumHeadForalls.code), ("Expr.isConstOf", ``Lean.Expr.isConstOf, Lean.Expr.isConstOf.code), ("Name.getPrefix", ``Lean.Name.getPrefix, Lean.Name.getPrefix.code), ("Name.isAnonymous", ``Lean.Name.isAnonymous, Lean.Name.isAnonymous.code), ("Level.isNeverZero", ``Lean.Level.isNeverZero, Lean.Level.isNeverZero.code),
      ("Exprs.isHave", ``Exprs.isHave, Exprs.isHave.code), ("Exprs.hasFVar", ``Exprs.hasFVar, Exprs.hasFVar.code), ("Exprs.bothData", ``Exprs.bothData, Exprs.bothData.code), ("Exprs.hashOf", ``Exprs.hashOf, Exprs.hashOf.code), ("Exprs.ups", ``Exprs.ups, Exprs.ups.code),
      ("Exprs.hashes", ``Exprs.hashes, Exprs.hashes.code), ("Exprs.remember", ``Exprs.remember, Exprs.remember.code), ("Exprs.firstWith", ``Exprs.firstWith, Exprs.firstWith.code)] do
    IO.println s!"own;{name};{← stacks claims f};{numbers (code.map (·.toNat))}"
  for line in ← Exprs.lines do IO.println line
  -- Functions that work with references.
  for (name, f, bytes) in codes_of Tests.Refs do
    IO.println s!"refs;Refs.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- Functions that get another function, and the ones to hand over. The stack is what they need if a call of what they get needs as much as the greediest of those.
  for (name, f, bytes) in codes_of Tests.Handed do
    IO.println s!"hand;Handed.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))}"
  -- Functions that make new ones: their own code, and the code of those. The first line is the code that calls a function by its word.
  IO.println s!"new;Fresh.call;0;{numbers (X86.handed.map (·.toNat))};"
  for ((name, f, bytes), block) in (codes_of Tests.Fresh).zip (blocks_of Tests.Fresh) do
    IO.println s!"new;Fresh.{name};{← stacks claims f};{numbers (bytes.map (·.toNat))};{numbers (block.map (·.toNat))}"
