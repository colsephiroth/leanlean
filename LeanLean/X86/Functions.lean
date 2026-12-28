import LeanLean.Functions
import LeanLean.X86.Straight

/-! # Layer 5: how an x86-64 chip calls a function that somebody handed over

The function's cell says where its code is. So get that address, and jump there. -/

namespace LeanLean.X86
open Compile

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

/-- **It's right**, whatever the function is and wherever its code is. -/
theorem handed_right (lib : Lib linux leanCounts) {α β : Type} [MadeOf α] [MadeOf β] (desk : Word) (f : Erased (α → β)) (w : Word) (x : Erased (Held α)) (v : Word) (spare : Erased Word) (y : Erased Made) (R : Erased (List Holder))
    (b n : Erased Nat) (P : Pool 64)
    (h : (LeanLean.Fine leanCounts desk P.bytes.out (.value w (made f.out) :: .value v (made x.out) :: .note spare.out :: R.out) ∧ y.out = made (applied f.out x.out) ∧ b.out + lib.room f.out x.out.get spare.out ≤ P.bytes.out.left desk + n.out ∧ Enough spare.out) ∧ Few leanCounts R.out (spare.out.toNat + 1024)) :
    Comes lib.on handed (desk, w, v, P) (lib.calling desk f w x v spare y R b n P h) spare.out.toNat :=
  jumps.calling (onLinux.with ⟨rfl, rfl⟩ lib.base lib.text) (show 4 ≤ 6 by decide) desk f w x v spare y R b n P h

end LeanLean.X86
