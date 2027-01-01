import Tests.X86.Maps
import Tests.X86.MapsInsert
import Tests.X86.LoopCheats
import Tests.X86.PoolCheats

/-! What the claims about a `USize` and about hash maps say, written out, and wrong code, which doesn't get past them.

Lean's logic leaves open if a `USize` has 32 or 64 bits. Where the answer goes by that, the claim has `System.Platform.numBits = 64` in front. -/

namespace Tests
open LeanLean Compile LeanLean.X86

/-! ## The claims -/

/-- **Math:** numBits = 64 ⇒ for every hash h < 2⁶⁴ and every size s < 2⁶⁴, the code always comes back from (h, s) with mapPlace(h, s)

**English:** this is where a hash map looks for a key, for every hash and every number of lists that fits in a register. With 32 bits, `mapPlace` would be another number, and the claim says nothing about that. -/
theorem mapPlace_compiled (wide : System.Platform.numBits = 64) (hash : UInt64) (size : Nat) (fits : size < 2 ^ 64) :
    Returns linux mapPlace.code (hash, size) (mapPlace hash size) := mapPlace.compiled wide hash size fits

/-- **Math:** numBits = 64 ⇒ the place is h mod s, for s = 2ᵏ with k < 64

**English:** and that number is what it should be. A map always has a power of two lists, so the place is one of them. -/
theorem mapPlace_is (wide : System.Platform.numBits = 64) (hash : UInt64) (k : Nat) (small : k < 64) : mapPlace hash (2 ^ k) = hash.toNat % 2 ^ k := by
  have few : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) small
  have pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have one : (1 : USize) ≤ USize.ofNat (2 ^ k) := by
    rw [USize.le_iff_toNat_le, USize.toNat_ofNat', wide, Nat.mod_eq_of_lt few]; simp; exact pos
  rw [mapPlace, USize.toNat_and, USize.toNat_sub_of_le _ _ one, USize.toNat_ofNat', wide, Nat.mod_eq_of_lt few, UInt64.toNat_toUSize, wide, Nat.mod_eq_of_lt (UInt64.toNat_lt _)]
  simp

/-- **Math:** for all a and b, the code always comes back from (a, b) with eitherWay(a, b)

**English:** this function gives the same for both sizes, so there's nothing in front of its claim. -/
theorem eitherWay_compiled (a b : USize) : Returns linux eitherWay.code (a, b) (eitherWay a b) := eitherWay.compiled a b

namespace Making

/-- **Math:** numBits = 64 ⇒ for every map m and all k and v, the code always comes back from (m, k, v) with m[k ↦ v], or with 0 if there were fewer than room(m, k, v) boxes that nobody had ever used

**English:** this is the whole claim about putting something in a map. The map, the key and the value can be of any size. `others` are all the other values in the pool. They stay as they are, and no memory gets lost. -/
theorem putIn_compiled (wide : System.Platform.numBits = 64) (m : Std.HashMap Nat Nat) (k v : Nat) (desk mw kw vw : Word) (others : List Holder) (P : Pool)
    (h : Fine leanCounts desk P.bytes.out (.value mw (made m) :: .value kw (made k) :: .value vw (made v) :: others)) :
    Makes linux putIn.code leanCounts desk (desk, mw, kw, vw, P) (m.insert k v) others P (putIn.room m k v) 816 := putIn.compiled wide m k v desk mw kw vw others P h

example : isIn (putIn {} 3 4) 3 = true ∧ lookIn (putIn (putIn {} 3 4) 3 5) 3 = some 5 ∧ isIn (dropFrom (putIn {} 3 4) 3) 3 = false := by simp [isIn, putIn, lookIn, dropFrom]
example (xs : Array Nat) (i : USize) (x : Nat) (h : i.toNat < xs.size) : atPlace (putAt xs i x h) i (by simpa [putAt] using h) = x := by simp [atPlace, putAt, Array.uset]

end Making
end Tests

namespace Tests.X86
open LeanLean Compile LeanLean.X86 Tests.Making

/-! ## Code for the wrong place -/

def FindsThePlace (code : List Byte) : Prop := System.Platform.numBits = 64 → ∀ (hash : UInt64) (size : Nat), size < 2 ^ 64 → Returns linux code (hash, size) (mapPlace hash size)
theorem mapPlace_finds : FindsThePlace mapPlace.code := mapPlace.compiled

/-- What should be there in the end. -/
def InPlace (hash : UInt64) (k : Nat) (t : chip.S) : Prop := t.1.pc = 100 ∧ t.1.r rax = BitVec.ofNat 64 (hash.toNat % 2 ^ k)
instance (hash : UInt64) (k : Nat) (t : chip.S) : Decidable (InPlace hash k t) := by unfold InPlace; infer_instance

theorem caught_in_the_wrong_place {code : List Byte} (wide : System.Platform.numBits = 64) (hash : UInt64) (k n : Nat) (small : k < 64) (short : code.length ≤ 100)
    (stop : ((linux.until 100).step (runs n (tryTwo code hash (.ofNat (2 ^ k))))).isNone) (wrong : ¬ InPlace hash k (runs n (tryTwo code hash (.ofNat (2 ^ k))))) : ¬ FindsThePlace code := by
  intro keeps
  have few : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) small
  have call : Call linux code 0 100 (hash, 2 ^ k) (tryTwo code hash (.ofNat (2 ^ k))) := by
    refine ⟨testMem_loaded short, rfl, ⟨fun i hi => ?_, nofun, nofun⟩, slip_is_right short _ _, fun _ h => absurd rfl h, outside_code short, fun _ h => (no_stack h).elim, fun _ _ => trivial, trivial⟩
    match i, hi with | 0, _ | 1, _ => rfl
  obtain ⟨t, run, back, has, -⟩ := (keeps wide hash (2 ^ k) few).answers _ _ _ call
  have stop' : (linux.until 100).step t = none := ite_eq_left (c := linux.BackAt 100 t) back
  have same : t = runs n (tryTwo code hash (.ofNat (2 ^ k))) := by
    have r := one_end (runFor_reaches n _) (Option.isNone_iff_eq_none.1 stop) run
    refine (r.induct (motive := fun u => u = t) rfl ?_).symm
    rintro v w es - st rfl; rw [stop'] at st; cases st
  have there := Option.some.inj (has.words 0 (by decide : 0 < 1))
  exact wrong (same ▸ ⟨back, there.trans (congrArg (BitVec.ofNat 64) (mapPlace_is wide hash k small))⟩)

example : InPlace 0x123456789abcdef7 4 (runs 30 (tryTwo mapPlace.code 0x123456789abcdef7 16)) := by decide +kernel

/-- It forgets to take 1 away from the number of lists. With 16 lists, every key would be in the first one or behind the last one. -/
def oneTooMany : List Byte := assemble [.mov rax rdi, .and rax rsi, .ret]
theorem one_too_many (wide : System.Platform.numBits = 64) : ¬ FindsThePlace oneTooMany := caught_in_the_wrong_place wide 5 4 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- This would be right if a `USize` had 32 bits: it only looks at the lower half of the hash. Nobody notices with fewer than 2³² lists, and the claim is about all of them. -/
def onlyHalf : List Byte := assemble [.num rax 0xffffffff, .and rax rdi, .num rcx 1, .sub rsi rcx, .and rax rsi, .ret]
example : InPlace 0x123456789abcdef7 4 (runs 30 (tryTwo onlyHalf 0x123456789abcdef7 16)) := by decide +kernel
theorem only_half (wide : System.Platform.numBits = 64) : ¬ FindsThePlace onlyHalf := caught_in_the_wrong_place wide 0x123456789abcdef7 40 30 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-! ## A map that lost something

What a cheat leaves behind can't be a pool where everything is right, whatever it wrote down. -/

/-- A word stands for one number only, if it's small enough for a word. -/
theorem one_number {M : List Obj} {w : Word} {m n : Nat} (a : Is leanLayout M w (made m)) (b : Is leanLayout M w (made n)) (sm : m < 2 ^ 63) (sn : n < 2 ^ 63) : m = n := by
  have is (n : Nat) : leanLayout.nat.of n = 2 * n + 1 := rfl
  cases a with
  | big _ _ _ _ _ _ _ big => rw [is] at big; omega
  | nat _ wm =>
    cases b with
    | big _ _ _ _ _ _ _ big => rw [is] at big; omega
    | nat _ wn =>
      have := congrArg BitVec.toNat (wm.symm.trans wn)
      rw [is, is, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this; omega

/-- **Math:** a word can't stand for both m and n, if |m| ≠ |n| and both are below 2⁶³

**English:** the code puts something new in a map, or takes something out, and somebody else has that map too. Then it has to leave the old one alone and answer with another one. If it answers with the same word, then either the answer is wrong,
or the other one's map has changed. That catches two cheats: one that hands back the map as it was, and one that changes a shared map anyway. -/
theorem nobody_loses_an_entry {desk w : Word} {c : Piece} {R : List Holder} {m n : Std.HashMap Nat Nat} (few : m.size < 2 ^ 63 ∧ n.size < 2 ^ 63) (other : m.size ≠ n.size) :
    ¬ Fine leanCounts desk c (.value w (made m) :: .value w (made n) :: R) := by
  rintro ⟨M, free, lo, hi, g, r, is⟩
  have a := is w _ (.head _)
  have b := is w _ (.tail _ (.head _))
  have made_ (m : Std.HashMap Nat Nat) : ∃ rest, made m = .cell 0 [.linked (made m.size), .linked rest] := ⟨_, rfl⟩
  obtain ⟨ra, ea⟩ := made_ m
  obtain ⟨rb, eb⟩ := made_ n
  rw [ea] at a; rw [eb] at b
  cases a with
  | cell o ho _ at_ _ _ words parts links =>
  cases b with
  | cell o' ho' _ at_' _ _ words' parts' links' =>
  obtain rfl := same_obj r.once ho ho' (at_.trans at_'.symm)
  have e : words 0 = words' 0 := by have := congrArg (·[0]?) (parts.symm.trans parts'); simpa [linkedTo] using this
  exact other (one_number (links 0 _ rfl) (e ▸ links' 0 _ rfl) few.1 few.2)

end Tests.X86
