import LeanLean.Machine.Arm

/-! Descriptions of Arm that are wrong on purpose, for `CasesArm.lean`. It's the same as in `WrongX86.lean`: each one has a mistake that somebody could make, `CasesArm.lean` finds a case where it shows, and
`compare_arm.py` has to notice it. Nothing here is used for a proof. -/

namespace WrongArm
open LeanLean Arm

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- What a description says about one instruction: the core and the memory afterwards. `none` means that it has no meaning. -/
abbrev Says := Option (Core × Mem 64)

/-- What's wrong with it, and what it says from a state if this instruction is next. `none` on the outside means that it says the same as ours there. The first `Says` is ours. -/
structure Wrong where
  what : String
  says : Says → Core → Mem 64 → Instr → Option Says

/-- The core after the instruction, if it did nothing else. -/
def next (c : Core) : Core := { c with pc := c.pc + 4 }
/-- The bytes of a number the other way around. -/
def turned (v : Word) : Word :=
  v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8

/-- Only a state that has a meaning can have a wrong one. The same as ours, but with something else in the flags, the core or the memory. -/
def flags (f : Flags → Flags) (ours : Says) : Option Says := ours.map fun (c, m) => some ({ c with flags := f c.flags }, m)
def core (f : Core → Core) (ours : Says) : Option Says := ours.map fun (c, m) => some (f c, m)
def memory (f : Mem 64 → Mem 64) (ours : Says) : Option Says := ours.map fun (c, m) => some (c, f m)
/-- Something else altogether, where ours has a meaning. -/
def instead (c : Core) (m : Mem 64) (ours : Says) : Option Says := ours.map fun _ => some (c, m)

/-- Where a load or a store looks. -/
def far (c : Core) : Instr → Option Word
  | .strb _ n k | .ldrb _ n k => some (c.base n + k.setWidth 64)
  | .str _ n k | .ldr _ n k => some (c.base n + (k ++ 0#3).setWidth 64)
  | _ => none

/-- The ones that are about a certain instruction. -/
def special : List Wrong := [
  -- The flags.
  ⟨"cmp: carry the way Intel has it", fun o _ _ i => match i with | .cmp .. => flags (fun f => { f with carry := !f.carry }) o | _ => none⟩,
  ⟨"cmp with a number: carry only if it's strictly above", fun o c _ i => match i with | .cmpNum n k => flags (fun f => { f with carry := (k.setWidth 64 : Word).toNat < (c.base n).toNat }) o | _ => none⟩,
  ⟨"cmp with a number: never says equal", fun o _ _ i => match i with | .cmpNum .. => flags (fun f => { f with zero := false }) o | _ => none⟩,
  ⟨"sub with a number: sets the flags", fun o c _ i => match i with | .subNum _ n k => flags (fun _ => .ofSub (c.base n) (k.setWidth 64)) o | _ => none⟩,
  -- Is number 31 a zero or the stack pointer?
  ⟨"cmp with a number: 31 is a zero", fun o c m i => match i with | .cmpNum n k => instead { next c with flags := .ofSub (c.get n) (k.setWidth 64) } m o | _ => none⟩,
  ⟨"cmp: 31 is sp", fun o c m i => match i with | .cmp n k => instead { next c with flags := .ofSub (c.base n) (c.get k) } m o | _ => none⟩,
  ⟨"add: 31 is sp", fun o c m i => match i with | .add d n k => instead (next (c.setBase d (c.base n + c.get k))) m o | _ => none⟩,
  ⟨"add with a number: 31 is a zero", fun o c m i => match i with | .addNum d n k => instead (next (c.set d (c.get n + k.setWidth 64))) m o | _ => none⟩,
  ⟨"mvn: 31 is sp", fun o c m i => match i with | .mvn d k => instead (next (c.set d (~~~ c.base k))) m o | _ => none⟩,
  ⟨"strb: stores sp for 31", fun o c m i => match i with | .strb t n k => memory (fun _ a => if a = c.base n + k.setWidth 64 then (c.base t).setWidth 8 else m a) o | _ => none⟩,
  ⟨"ldr: the address in 31 is a zero", fun o c m i => match i with | .ldr t n k => if n = 31 then instead (next (c.set t (wordAt m ((k ++ 0#3).setWidth 64)))) m o else none | _ => none⟩,
  -- What comes out.
  ⟨"add with a number: the number has a sign", fun o c m i => match i with | .addNum d n k => instead (next (c.setBase d (c.base n + k.signExtend 64))) m o | _ => none⟩,
  ⟨"str: the distance isn't times 8", fun o c m i => match i with | .str t n k => memory (fun _ => putWord m (c.base n + k.setWidth 64) (c.get t)) o | _ => none⟩,
  ⟨"ldr: the highest byte comes first", fun o _ _ i => match i with | .ldr t _ _ => core (fun c => c.set t (turned (c.get t))) o | _ => none⟩,
  ⟨"ldrb: the byte has a sign", fun o c m i => match i with | .ldrb t n k => instead (next (c.set t ((m (c.base n + k.setWidth 64)).signExtend 64))) m o | _ => none⟩,
  ⟨"movk: clears the rest", fun o c m i => match i with | .movk d v => instead (next (c.set d ((v ++ 0#16).setWidth 64))) m o | _ => none⟩,
  ⟨"uxtb: keeps the rest", fun o c m i => match i with | .uxtb d n => instead (next (c.set d ((c.get d).extractLsb' 8 56 ++ (c.get n).setWidth 8))) m o | _ => none⟩,
  ⟨"sub: the other way around", fun o c m i => match i with | .sub d n k => instead (next (c.set d (c.get k - c.get n))) m o | _ => none⟩,
  ⟨"udiv: by 0 gives only ones", fun o c m i => match i with | .udiv d _ k => if c.get k = 0 then instead (next (c.set d (-1))) m o else none | _ => none⟩,
  ⟨"udiv: by 0 has no meaning", fun o c _ i => match i with | .udiv _ _ k => if c.get k = 0 ∧ o.isSome then some none else none | _ => none⟩,
  ⟨"udiv: with signs", fun o c m i => match i with | .udiv d n k => instead (next (c.set d (BitVec.sdiv (c.get n) (c.get k)))) m o | _ => none⟩,
  ⟨"msub: the other way around", fun o c m i => match i with | .msub d n k a => instead (next (c.set d (c.get n * c.get k - c.get a))) m o | _ => none⟩,
  ⟨"lsl: 64 places or more give 0", fun o c m i => match i with | .lsl d n k => instead (next (c.set d (if 64 ≤ (c.get k).toNat then 0 else c.get n <<< (c.get k).toNat))) m o | _ => none⟩,
  ⟨"lsr: with copies of the highest bit", fun o c m i => match i with | .lsr d n k => instead (next (c.set d (BitVec.sshiftRight (c.get n) ((c.get k).toNat % 64)))) m o | _ => none⟩,
  ⟨"ubfm: s bits, and not s + 1", fun o c m i => match i with
    | .ubfm d n r s => instead (next (c.set d (let y := (c.get n).toNat % 2 ^ s.toNat; BitVec.ofNat 64 (if r.toNat ≤ s.toNat then y / 2 ^ r.toNat else y * 2 ^ (64 - r.toNat))))) m o | _ => none⟩,
  ⟨"ubfm: goes the other way if r = s", fun o c m i => match i with
    | .ubfm d n r s => if r = s then instead (next (c.set d (BitVec.ofNat 64 ((c.get n).toNat % 2 ^ (s.toNat + 1) * 2 ^ (64 - r.toNat))))) m o else none | _ => none⟩,
  -- Where it goes on.
  ⟨"bl: x30 is its own address", fun o c _ i => match i with | .bl _ => core (·.set 30 c.pc) o | _ => none⟩,
  ⟨"b: counted from the next instruction", fun o _ _ i => match i with | .b _ => core next o | _ => none⟩,
  ⟨"b.hs: only if it's strictly above", fun o c m i => match i with | .bhs _ => if c.flags.zero then instead (next c) m o else none | _ => none⟩,
  ⟨"b.ne: the other way around", fun o c m i => match i with | .bne k => instead { c with pc := if c.flags.zero then c.pc + (k ++ 0#2).signExtend 64 else c.pc + 4 } m o | _ => none⟩,
  -- Memory.
  ⟨"strb: also changes the byte after it", fun o c _ i => match i with | .strb _ n k => memory (fun m a => if a = c.base n + k.setWidth 64 + 1 then 0 else m a) o | _ => none⟩,
  ⟨"str: stores 16 bytes", fun o c _ i => match i with | .str t n k => memory (putWord · (c.base n + (k ++ 0#3).setWidth 64 + 8) (c.get t)) o | _ => none⟩,
  ⟨"add: also clears the eight bytes at the address in xn", fun o c _ i => match i with | .add _ n _ => memory (putWord · (c.get n) 0) o | _ => none⟩,
  ⟨"ldrb: also clears the byte that it loads", fun o c _ i => match i with | .ldrb .. => memory (fun m a => if some a = far c i then 0 else m a) o | _ => none⟩,
  -- What the chip refuses.
  ⟨"a load or a store takes any stack pointer", fun o c m i => if o.isNone ∧ c.Ready ∧ ¬ c.Level i then some (some (c.exec m i)) else none⟩,
  ⟨"a load or a store takes a stack pointer that's a multiple of 8", fun o c m i => if o.isNone ∧ c.Ready ∧ ¬ c.Level i ∧ c.sp.toNat % 8 = 0 then some (some (c.exec m i)) else none⟩,
  ⟨"it runs an instruction at any address", fun o c m i => if o.isNone ∧ c.pc.toNat % 4 ≠ 0 ∧ c.Level i ∧ (List.range 4).all (fun k => !c.wrote (c.pc + BitVec.ofNat 64 k)) then some (some (c.exec m i)) else none⟩,
  ⟨"it runs bytes that it has written itself", fun o c m i => if o.isNone ∧ c.pc.toNat % 4 = 0 ∧ c.Level i then some (some (c.exec m i)) else none⟩]

/-- What each kind of instruction could get wrong. The number is the address where it loads or stores, if it does that at all. Each kind has to come up with each flag on and off. -/
def anyKind : List (String × (Says → Core → Word → Option Says)) :=
  let each (f : String) (get : Flags → Bool) (set : Flags → Bool → Flags) : List (String × (Says → Core → Word → Option Says)) :=
    [(s!"{f} is always off", fun o _ _ => if o.any fun s => get s.1.flags then flags (set · false) o else none),
      (s!"{f} is always on", fun o _ _ => if o.any fun s => !get s.1.flags then flags (set · true) o else none)]
  let more : List (String × (Says → Core → Word → Option Says)) := [("it has no meaning", fun o _ _ => o.map fun _ => none),
    ("it goes on one instruction further", fun o _ _ => core next o),
    ("it changes a register that it has nothing to do with", fun o _ _ => core (fun c => c.set 13 (c.x 13 + 1)) o),
    ("it changes the stack pointer", fun o _ _ => core (fun c => { c with sp := c.sp + 16 }) o),
    ("it changes a byte that it has nothing to do with", fun o _ spot => memory (fun m a => if a = spot + 8 then m a + 1 else m a) o),
    ("it writes to a box, and says that it doesn't", fun o c spot => (o.filter fun (k, _) => (List.range 8).any fun j => k.wrote (spot + BitVec.ofNat 64 j) && !c.wrote (spot + BitVec.ofNat 64 j)).bind fun s => core (fun k => { k with wrote := c.wrote }) (some s)),
    ("it says that it writes to a box, and doesn't", fun o _ spot => core (fun k => { k with wrote := fun a => a = spot + 8 || k.wrote a }) o),
    ("it forgets what the core wrote before", fun o c _ => core (fun k => { k with wrote := fun a => k.wrote a && !c.wrote a }) o)]
  each "negative" (·.negative) (fun f v => { f with negative := v }) ++ each "zero" (·.zero) (fun f v => { f with zero := v }) ++ each "carry" (·.carry) (fun f v => { f with carry := v }) ++
  each "over" (·.over) (fun f v => { f with over := v }) ++ more

/-- These can't be: there's no case where they'd differ from ours. -/
def never : Instr → List String
  | .strb .. | .str .. => []
  | _ => ["it writes to a box, and says that it doesn't"]

end WrongArm
