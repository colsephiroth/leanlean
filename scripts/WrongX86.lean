import LeanLean.X86

/-! Descriptions of x86-64 that are wrong on purpose, for `CasesX86.lean`. Each one is like ours, apart from one mistake that somebody could make. `CasesX86.lean` looks for a case where the mistake shows, and stops
if there's none. Then `compare_x86.py` has to notice it on a real chip. So a comparison that doesn't look at something, or cases that never get there, can't stay hidden.

Nothing here is used for a proof. -/

namespace WrongX86
open LeanLean X86

-- This only tries things out, so a wrong default could only make a test fail.
set_option linter.panic false

/-- What a description says about one instruction: the core and the memory afterwards. `none` means that it has no meaning. -/
abbrev Says := Option (Core × Mem 64)

/-- What's wrong with it, and what it says from a state if this instruction is next. `none` on the outside means that it says the same as ours there. The first `Says` is ours. -/
structure Wrong where
  what : String
  says : Says → Core → Mem 64 → Instr → Option Says

/-- The core after the instruction, if it did nothing else. -/
def next (c : Core) (i : Instr) : Core := { c with pc := c.pc + BitVec.ofNat 64 i.bytes.length }
def signed (v : BitVec 32) : Word := v.signExtend 64
def plain (v : BitVec 32) : Word := v.setWidth 64
/-- The bytes of a number the other way around. -/
def turned (v : Word) : Word :=
  v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++ v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8

/-- Only a state that has a meaning can have a wrong one. The same as ours, but with something else in the flags, the core or the memory. -/
def flags (f : Flags → Flags) (ours : Says) : Option Says := ours.map fun (c, m) => some ({ c with flags := f c.flags }, m)
def core (f : Core → Core) (ours : Says) : Option Says := ours.map fun (c, m) => some (f c, m)
def memory (f : Mem 64 → Mem 64) (ours : Says) : Option Says := ours.map fun (c, m) => some (c, f m)
/-- Something else altogether, where ours has a meaning. -/
def instead (s : Core × Mem 64) (ours : Says) : Option Says := ours.map fun _ => some s

/-- Moving bits, with a different idea of how far, or of which bit falls out. -/
def moved (c : Core) (m : Mem 64) (i : Instr) (d : Reg) (n out : Nat) (left : Bool) : Core × Mem 64 :=
  let v := if left then c.r d <<< n else c.r d >>> n
  ({ (next c i).set d v with flags := .ofShift c.flags n v ((c.r d).getLsbD out) (v.msb != (c.r d).msb) }, m)

/-- What `div` puts in the registers. -/
def divided (c : Core) (m : Mem 64) (i : Instr) (n s : Nat) : Core × Mem 64 :=
  ({ ((next c i).set rax (BitVec.ofNat 64 (n / s))).set rdx (BitVec.ofNat 64 (n % s)) with flags := .unknown }, m)

/-- The ones that are about a certain instruction. -/
def special : List Wrong := [
  -- The flags.
  ⟨"add: the signed answer fits when it would for sub", fun o c _ i => match i with | .add d s => flags (fun f => { f with over := (Flags.ofSub (c.r d) (c.r s)).over }) o | _ => none⟩,
  ⟨"sub: half with ≤ in the place of <", fun o c _ i => match i with | .sub d s => flags (fun f => { f with half := some ((c.r d).toNat % 16 ≤ (c.r s).toNat % 16) }) o | _ => none⟩,
  ⟨"sub: carry the way Arm has it", fun o _ _ i => match i with | .sub .. => flags (fun f => { f with carry := f.carry.map (!·) }) o | _ => none⟩,
  ⟨"cmp: parity of all 64 bits", fun o c _ i => match i with | .cmp a b => flags (fun f => { f with parity := some (((List.range 64).countP (c.r a - c.r b).getLsbD) % 2 = 0) }) o | _ => none⟩,
  ⟨"cmp with a number: the number has no sign", fun o c m i => match i with | .cmpNum a v => instead ({ next c i with flags := .ofSub (c.r a) (plain v) }, m) o | _ => none⟩,
  ⟨"and: carry stays as it was", fun o c _ i => match i with | .and .. => flags (fun f => { f with carry := c.flags.carry }) o | _ => none⟩,
  ⟨"and: half is off, and the manual leaves it open", fun o _ _ i => match i with | .and .. => flags (fun f => { f with half := some false }) o | _ => none⟩,
  ⟨"imul: zero says if the answer is 0, and the manual leaves it open", fun o c _ i => match i with | .mul a b => flags (fun f => { f with zero := some (c.r a * c.r b = 0) }) o | _ => none⟩,
  ⟨"imul: carry as for numbers without a sign", fun o c _ i => match i with | .mul a b => flags (fun f => { f with carry := some (2 ^ 64 ≤ (c.r a).toNat * (c.r b).toNat) }) o | _ => none⟩,
  ⟨"div: the flags stay, and the manual leaves them open", fun o c _ i => match i with | .div .. => flags (fun _ => c.flags) o | _ => none⟩,
  ⟨"not: sets zero", fun o c _ i => match i with | .not d => flags (fun f => { f with zero := some (~~~ c.r d = 0) }) o | _ => none⟩,
  ⟨"shl by cl: carry is the bit next to it", fun o c m i => match i with | .shl d => let n := (c.r rcx).toNat % 64; instead (moved c m i d n (63 - n) true) o | _ => none⟩,
  ⟨"shr by a number: carry is the bit next to it", fun o c m i => match i with | .shrNum d n => instead (moved c m i d n.toNat n.toNat false) o | _ => none⟩,
  ⟨"shr by cl: over is the other way around for 1 place", fun o c _ i => match i with | .shr _ => if (c.r rcx).toNat % 64 = 1 then flags (fun f => { f with over := f.over.map (!·) }) o else none | _ => none⟩,
  ⟨"shl by a number: over is the other way around for 1 place", fun o _ _ i => match i with | .shlNum _ n => if n = 1 then flags (fun f => { f with over := f.over.map (!·) }) o else none | _ => none⟩,
  ⟨"shl by a number: 0 places change the flags", fun o c _ i => match i with | .shlNum d n => if n = 0 then flags (fun _ => { Flags.ofBits (c.r d) with carry := none, over := none }) o else none | _ => none⟩,
  ⟨"shl by cl: 0 places change the flags", fun o c _ i => match i with | .shl d => if (c.r rcx).toNat % 64 = 0 then flags (fun _ => { Flags.ofBits (c.r d) with carry := none, over := none }) o else none | _ => none⟩,
  ⟨"shl by a number: over is known for more than 1 place, and the manual leaves it open", fun o c _ i => match i with
    | .shlNum d n => if 1 < n.toNat then flags (fun f => { f with over := some ((c.r d <<< n.toNat).msb != (c.r d).msb) }) o else none | _ => none⟩,
  -- What comes out.
  ⟨"shr by cl: how far is in seven bits", fun o c m i => match i with | .shr d => let n := (c.r rcx).toNat % 128; instead (moved c m i d n (n - 1) false) o | _ => none⟩,
  ⟨"shl by cl: how far is in five bits", fun o c m i => match i with | .shl d => let n := (c.r rcx).toNat % 32; instead (moved c m i d n (64 - n) true) o | _ => none⟩,
  ⟨"sub: the other way around", fun o c m i => match i with | .sub d s => instead ({ (next c i).set d (c.r s - c.r d) with flags := .ofSub (c.r s) (c.r d) }, m) o | _ => none⟩,
  ⟨"mov: the other way around", fun o c m i => match i with | .mov d s => instead ((next c i).set s (c.r d), m) o | _ => none⟩,
  ⟨"add with a number: the number has no sign", fun o c m i => match i with | .addNum d v => instead ({ (next c i).set d (c.r d + plain v) with flags := .ofAdd (c.r d) (plain v) }, m) o | _ => none⟩,
  ⟨"mov with a number: the number has a sign", fun o c m i => match i with | .num d v => instead ((next c i).set d (signed v), m) o | _ => none⟩,
  ⟨"load: the byte has a sign", fun o c m i => match i with | .load d b k => instead ((next c i).set d ((m (c.r b + signed k)).signExtend 64), m) o | _ => none⟩,
  ⟨"load: the rest of the register stays", fun o c m i => match i with | .load d b k => instead ((next c i).set d ((c.r d).extractLsb' 8 56 ++ m (c.r b + signed k)), m) o | _ => none⟩,
  ⟨"load: the distance has no sign", fun o c m i => match i with | .load d b k => instead ((next c i).set d ((m (c.r b + plain k)).setWidth 64), m) o | _ => none⟩,
  ⟨"mov of four bytes: the upper half stays", fun o c m i => match i with | .low32 d s => instead ((next c i).set d ((c.r d).extractLsb' 32 32 ++ (c.r s).extractLsb' 0 32), m) o | _ => none⟩,
  ⟨"movzx: ah, ch, dh and bh for the registers 4 to 7", fun o c m i => match i with
    | .low d s => if 4 ≤ s.toNat ∧ s.toNat < 8 then instead ((next c i).set d (((c.r (s - 4)) >>> 8 |>.setWidth 8).setWidth 64), m) o else none | _ => none⟩,
  ⟨"cmovne: the other way around", fun o c m i => match i with | .movne d s => instead (if c.flags.zero = some true then (next c i).set d (c.r s) else next c i, m) o | _ => none⟩,
  -- Dividing. The chip stops the program if there's no answer that fits.
  ⟨"div: the answer and the rest swapped", fun o c m i => match i with
    | .div s => let n := 2 ^ 64 * (c.r rdx).toNat + (c.r rax).toNat; let k := (c.r s).toNat
      instead ({ ((next c i).set rdx (BitVec.ofNat 64 (n / k))).set rax (BitVec.ofNat 64 (n % k)) with flags := .unknown }, m) o | _ => none⟩,
  ⟨"div: doesn't look at rdx", fun o c m i => match i with | .div s => instead (divided c m i (c.r rax).toNat (c.r s).toNat) o | _ => none⟩,
  ⟨"div: by 0 gives 0", fun _ c m i => match i with | .div s => if c.Fresh i ∧ c.r s = 0 then some (some (divided c m i (2 ^ 64 * (c.r rdx).toNat + (c.r rax).toNat) 0)) else none | _ => none⟩,
  ⟨"div: cuts off an answer that doesn't fit", fun o c m i => match i with
    | .div s => if o.isNone ∧ c.Fresh i ∧ c.r s ≠ 0 then some (some (divided c m i (2 ^ 64 * (c.r rdx).toNat + (c.r rax).toNat) (c.r s).toNat)) else none | _ => none⟩,
  -- Memory.
  ⟨"mov of eight bytes to memory: the highest byte comes first", fun o c _ i => match i with | .storeWord b k s => memory (putWord · (c.r b + signed k) (turned (c.r s))) o | _ => none⟩,
  ⟨"push rsp: the new rsp goes there", fun o c _ i => match i with | .push s => memory (putWord · (c.r rsp - 8) (c.pushed.r s)) o | _ => none⟩,
  ⟨"pop rsp: 8 more in the end", fun o _ _ i => match i with | .pop d => if d = rsp then core (fun k => k.set rsp (k.r rsp + 8)) o else none | _ => none⟩,
  ⟨"call: its own address goes on the stack", fun o c _ i => match i with | .call _ => memory (putWord · (c.r rsp - 8) c.pc) o | _ => none⟩,
  ⟨"mov of a byte to memory: also changes the byte after it", fun o c _ i => match i with | .store b k _ => memory (fun m a => if a = c.r b + signed k + 1 then 0 else m a) o | _ => none⟩,
  ⟨"mov of eight bytes to memory: stores 16", fun o c _ i => match i with | .storeWord b k s => memory (putWord · (c.r b + signed k + 8) (c.r s)) o | _ => none⟩,
  ⟨"mov: also clears the eight bytes at the address in s", fun o c _ i => match i with | .mov _ s => memory (putWord · (c.r s) 0) o | _ => none⟩,
  ⟨"load: also clears the byte that it loads", fun o c _ i => match i with | .load _ b k => memory (fun m a => if a = c.r b + signed k then 0 else m a) o | _ => none⟩,
  ⟨"pop: also clears what it takes off the stack", fun o c _ i => match i with | .pop _ => memory (putWord · (c.r rsp) 0) o | _ => none⟩,
  -- Where it goes on.
  ⟨"jne: the other way around", fun o c m i => match i with | .jne k => instead (if c.flags.zero = some true then { next c i with pc := (next c i).pc + signed k } else next c i, m) o | _ => none⟩,
  ⟨"jae: only if above", fun o c m i => match i with | .jae k => if c.flags.zero.isSome then instead (if c.flags.carry = some false ∧ c.flags.zero = some false then { next c i with pc := (next c i).pc + signed k } else next c i, m) o else none | _ => none⟩,
  ⟨"jmp: counted from its own first byte", fun o c m i => match i with | .jmp k => instead ({ c with pc := c.pc + signed k }, m) o | _ => none⟩,
  ⟨"jae: the distance has no sign", fun o c m i => match i with | .jae k => instead (if c.flags.carry = some true then next c i else { next c i with pc := (next c i).pc + plain k }, m) o | _ => none⟩,
  ⟨"ret: leaves rsp where it was", fun o c m i => match i with | .ret => instead ({ c with pc := wordAt m (c.r rsp) }, m) o | _ => none⟩,
  -- A flag that nobody knows.
  ⟨"jne: jumps if nobody knows zero", fun o c m i => match i with | .jne k => if o.isNone ∧ c.Fresh i ∧ c.flags.zero = none then some (some ({ next c i with pc := (next c i).pc + signed k }, m)) else none | _ => none⟩,
  ⟨"jae: goes on if nobody knows carry", fun o c m i => match i with | .jae _ => if o.isNone ∧ c.Fresh i ∧ c.flags.carry = none then some (some (next c i, m)) else none | _ => none⟩,
  ⟨"cmovne: copies if nobody knows zero", fun o c m i => match i with | .movne d s => if o.isNone ∧ c.Fresh i ∧ c.flags.zero = none then some (some ((next c i).set d (c.r s), m)) else none | _ => none⟩,
  -- Bytes that the core has just written.
  ⟨"it runs bytes that it has written itself", fun _ c m i => if ¬ c.Fresh i ∧ c.Able i then some (some (c.exec m i)) else none⟩]

/-- What each kind of instruction could get wrong. The number is the address where it loads or stores, if it does that at all. For flags, each kind has to come up with each of them on and off, unless that can't be.
The ones that nobody needs to look for are in `never`. -/
def anyKind : List (String × (Says → Core → Word → Option Says)) :=
  let each (f : String) (get : Flags → Option Bool) (set : Flags → Option Bool → Flags) : List (String × (Says → Core → Word → Option Says)) :=
    [(s!"{f} is always off", fun o _ _ => if (o.bind fun s => get s.1.flags) = some true then flags (set · (some false)) o else none),
      (s!"{f} is always on", fun o _ _ => if (o.bind fun s => get s.1.flags) = some false then flags (set · (some true)) o else none),
      (s!"nobody knows {f}", fun o _ _ => if (o.bind fun s => get s.1.flags).isSome then flags (set · none) o else none)]
  let more : List (String × (Says → Core → Word → Option Says)) := [("it has no meaning", fun o _ _ => o.map fun _ => none),
    ("it goes on one byte further", fun o _ _ => core (fun c => { c with pc := c.pc + 1 }) o),
    ("it changes a register that it has nothing to do with", fun o _ _ => core (fun c => c.set 13 (c.r 13 + 1)) o),
    ("it changes a byte that it has nothing to do with", fun o _ spot => memory (fun m a => if a = spot + 8 then m a + 1 else m a) o),
    ("it writes to a box, and says that it doesn't", fun o c spot => (o.filter fun (k, _) => (List.range 8).any fun j => k.wrote (spot + BitVec.ofNat 64 j) && !c.wrote (spot + BitVec.ofNat 64 j)).bind fun s => core (fun k => { k with wrote := c.wrote }) (some s)),
    ("it says that it writes to a box, and doesn't", fun o _ spot => core (fun k => { k with wrote := fun a => a = spot + 8 || k.wrote a }) o),
    ("it forgets what the core wrote before", fun o c _ => core (fun k => { k with wrote := fun a => k.wrote a && !c.wrote a }) o)]
  each "carry" (·.carry) (fun f v => { f with carry := v }) ++ each "parity" (·.parity) (fun f v => { f with parity := v }) ++ each "half" (·.half) (fun f v => { f with half := v }) ++
  each "zero" (·.zero) (fun f v => { f with zero := v }) ++ each "sign" (·.sign) (fun f v => { f with sign := v }) ++ each "over" (·.over) (fun f v => { f with over := v }) ++ more

/-- These can't be: there's no case where they'd differ from ours. -/
def never (i : Instr) : List String :=
  let unknown (l : List String) := l.flatMap fun f => [s!"{f} is always off", s!"{f} is always on", s!"nobody knows {f}"]
  let noStore := ["it writes to a box, and says that it doesn't"]
  match i with
  | .and .. | .or .. | .xor .. | .andNum .. | .orNum .. => ["carry is always off", "over is always off"] ++ unknown ["half"] ++ noStore
  | .mul .. => unknown ["parity", "half", "zero", "sign"] ++ noStore
  | .div .. => unknown ["carry", "parity", "half", "zero", "sign", "over"] ++ noStore
  | .store .. | .storeWord .. | .push .. | .call .. => []
  | _ => noStore

end WrongX86
