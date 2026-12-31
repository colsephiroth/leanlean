import LeanLean.Compiler.FunctionsOn
import LeanLean.Compiler.X86.Straight

/-! # Layer 5: how an x86-64 chip calls a function that somebody handed over

The function's cell says where its code is. So get that address, and jump there. -/

namespace LeanLean.X86
open Compile

universe u

/-- The address is the first link of the cell. It has a mark at the end, so that nobody takes it for the address of a cell, and `shr` takes that off again. -/
theorem jumps : Jumps asChip calls leanLayout.nat leanCounts.linkAt [.loadWord rax rsi 8, .shrNum rax 1] (.jmpReg rax) where
  goes _ := onward_goes (by simp [Onward]) _
  looks _ _ _ h := h.elim id fun h => h.elim False.elim False.elim
  stores _ _ h := h.elim id fun h => h.elim id id
  able _ := trivial
  still _ _ := ⟨id, id⟩
  there c m a small h := by
    show ((asChip.run (c, m) [.loadWord rax rsi 8, .shrNum rax 1]).1.r rax) = a
    show (((c.set rax (wordAt m (c.r rsi + 8))).r rax) >>> 1) = a
    rw [set_same, show wordAt m (c.r rsi + 8) = _ from h]
    exact (leanLayout.nat.back small).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  same c m := by
    have other (q : Reg) (h : q ≠ rax) : (asChip.exec (asChip.run (c, m) [.loadWord rax rsi 8, .shrNum rax 1]).1 m (.jmpReg rax)).1.r q = c.r q :=
      (set_other _ _ h).trans (set_other _ _ h)
    refine ⟨other rsp (by decide), fun i hi => other _ ?_, fun q hq => other _ ?_⟩
    · exact (by decide : ∀ i < 6, param i ≠ rax) i hi
    · exact (by decide : ∀ q ∈ theirs, q ≠ rax) q hq
  room := by decide

/-- The code of that. -/
def handed : List Byte := assemble [.loadWord rax rsi 8, .shrNum rax 1, .jmpReg rax]

/-- **Math:** if w stands for f and v for x, these three instructions always come back with a word for f(x), or with 0 if there's no room. They need no more stack than f does.

**English:** to call a function that somebody handed over, jump to the address in its cell. Then what comes back is what that function gives.

**Goal:** whenever a function in Lean's source calls one that it was handed, it goes through these three instructions. Everywhere else, the address is known when the code gets made.

**If:**
- `h`: the pool is in order and has a word for `f` and one for `x` in it, there's enough room and stack for `f`, and not too much is going on already.

**Proof:** a word for `f`. It leads to a cell, and the cell starts with an address. The word comes with a promise: the code at that address gives `f x` for every `x`. Somebody proved that when the
word was made.
- `X86.jumps`: the first instruction loads the address out of the cell, the second one takes a mark off, and the third one jumps there.
  Why: the word for `f` leads to that cell, and the caller holds it. So the code may look at it, and what's there is the address. An address of code has a mark at the end, so that nobody who cleans up
  takes it for a cell. Without the mark it's the address again. It fits, because the code is below address 2⁶³. Now the core is at the first byte of the other function. Nothing else that counts has
  changed: the arguments, the stack and the caller's registers are as they were.
- `Compile.Jumps.calling`: so it's as if somebody had called the other function.
  Why: all that a proper call needs is there. The code is in memory, the cell and the argument are in their registers, and a note says how much stack there is.
- `end`, `Lib.Stands`: and its promise says what comes back.
  Why: it comes back with a word for `f x`, or with 0 if there's no room. It goes straight back to the first caller, because the jump left no address of its own.

Nobody has to look at code and find out which function it is. The word brings the promise along. That the code is below 2⁶³ is a condition in the claim, and Linux always puts programs there. On Arm
it's the same with other instructions. -/
theorem handed_right (lib : Lib linux leanCounts) {α β : Type} [MadeOf α] [MadeOf β] (desk : Word) (f : Erased (α → β)) (w : Word) (x : Erased (Held α)) (v : Word) (spare : Erased Word) (y : Erased Made) (R : Erased (List Holder))
    (b n : Erased Nat) (P : Pool 64)
    (h : (LeanLean.Fine leanCounts desk P.bytes.out (.value w (made f.out) :: .value v (made x.out) :: .note spare.out :: R.out) ∧ y.out = made (applied f.out x.out) ∧ b.out + lib.room f.out x.out.get spare.out ≤ P.bytes.out.left desk + n.out ∧ Enough spare.out) ∧ Few leanCounts R.out (spare.out.toNat + 1024)) :
    Comes lib.on handed (desk, w, v, P) (lib.calling desk f w x v spare y R b n P h) spare.out.toNat :=
  jumps.calling (onLinux.with ⟨rfl, rfl⟩ lib.base lib.text) (show 4 ≤ 6 by decide) desk f w x v spare y R b n P h

/-- **The same for one that works with references.** It's the same code, and what comes with the word also says what's in the references then. -/
theorem acting_right (lib : Lib linux leanCounts) {α : Type u} {σ β : Type} [MadeOf α] [MadeOf β] (desk : Word) (F : Erased (α → Doing σ β)) (w : Word) (x : Erased (Held α)) (v : Word) (S : Erased LeanLean.Store)
    (world : Erased (ST.Internal.Void σ)) (spare : Erased Word) (y : Erased (Doing.Aim (ST.Out σ β))) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool 64)
    (h : lib.Acts desk F.out w x.out v S.out world.out spare.out y.out R.out b.out n.out P) :
    Comes lib.on handed (desk, w, v, P) (lib.acting desk F w x v S world spare y R b n P h) spare.out.toNat :=
  jumps.acting (onLinux.with ⟨rfl, rfl⟩ lib.base lib.text) (show 4 ≤ 6 by decide) desk F w x v S world spare y R b n P h

end LeanLean.X86
