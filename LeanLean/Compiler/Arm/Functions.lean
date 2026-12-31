import LeanLean.Compiler.FunctionsOn
import LeanLean.Compiler.Arm.Code

/-! # Layer 5: how an Arm chip calls a function that somebody handed over

The function's cell says where its code is. So get that address, and go on there. Register 30 still has the address to go back to, so the other function goes back to the first one's caller. -/

namespace LeanLean.Arm
open Compile

universe u

/-- `lsr x9, x9, #1`, the way Arm writes it, takes the mark off that keeps the address from being taken for a cell. -/
theorem jumps : Jumps asChip calls leanLayout.nat leanCounts.linkAt [.ldr 9 1 1, .ubfm 9 9 1 63] (.ret 9) where
  goes _ := ⟨⟨fun h => absurd h (by decide), rfl⟩, ⟨trivial, rfl⟩, trivial⟩
  looks _ _ _ h := h.elim id fun h => h.elim False.elim False.elim
  stores _ _ h := h.elim id fun h => h.elim id id
  able _ := trivial
  still _ _ := ⟨id, id⟩
  there c m a small h := by
    let c₁ : Core := { c.set 9 (wordAt m (c.get 1 + 8)) with pc := c.pc + 4 }
    show (c₁.set 9 (field (c₁.get 9) 1 63)).get 9 = a
    rw [set_same c₁ _ (by decide), show c₁.get 9 = wordAt m (c.get 1 + 8) from set_same c _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    have small : 2 * a.toNat + 1 < 2 ^ 64 := small
    have this : (wordAt m (c.get 1 + 8)).toNat = 2 * a.toNat + 1 := this.trans (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt small)
    have half (x : Word) : field x 1 63 = BitVec.ofNat 64 (x.toNat % 2 ^ 64 / 2) := rfl
    rw [half, BitVec.toNat_ofNat, this]; omega
  same c m := by
    have other (q : Reg) (h : q ≠ 9) : (asChip.exec (asChip.run (c, m) [.ldr 9 1 1, .ubfm 9 9 1 63]).1 m (.ret 9)).1.get q = c.get q :=
      (set_other _ _ h).trans (set_other _ _ h)
    refine ⟨rfl, fun i hi => other _ ?_, fun q hq => other _ ?_⟩
    · exact (by decide : ∀ i < 8, param i ≠ 9) i hi
    · exact (by decide : ∀ q ∈ theirs, q ≠ 9) q hq
  room := by decide

/-- The code of that. -/
def handed : List Byte := assemble [.ldr 9 1 1, .ubfm 9 9 1 63, .ret 9]

/-- **It's right**, whatever the function is and wherever its code is. -/
theorem handed_right (lib : Lib bare leanCounts) {α β : Type} [MadeOf α] [MadeOf β] (desk : Word) (f : Erased (α → β)) (w : Word) (x : Erased (Held α)) (v : Word) (spare : Erased Word) (y : Erased Made) (R : Erased (List Holder))
    (b n : Erased Nat) (P : Pool 64)
    (h : (LeanLean.Fine leanCounts desk P.bytes.out (.value w (made f.out) :: .value v (made x.out) :: .note spare.out :: R.out) ∧ y.out = made (applied f.out x.out) ∧ b.out + lib.room f.out x.out.get spare.out ≤ P.bytes.out.left desk + n.out ∧ Enough spare.out) ∧ Few leanCounts R.out (spare.out.toNat + 1024)) :
    Comes lib.on handed (desk, w, v, P) (lib.calling desk f w x v spare y R b n P h) spare.out.toNat :=
  jumps.calling (onBare.with ⟨rfl, rfl⟩ lib.base lib.text) (show 4 ≤ 8 by decide) desk f w x v spare y R b n P h

/-- **The same for one that works with references.** It's the same code, and what comes with the word also says what's in the references then. -/
theorem acting_right (lib : Lib bare leanCounts) {α : Type u} {σ β : Type} [MadeOf α] [MadeOf β] (desk : Word) (F : Erased (α → Doing σ β)) (w : Word) (x : Erased (Held α)) (v : Word) (S : Erased LeanLean.Store)
    (world : Erased (ST.Internal.Void σ)) (spare : Erased Word) (y : Erased (Doing.Aim (ST.Out σ β))) (R : Erased (List Holder)) (b n : Erased Nat) (P : Pool 64)
    (h : lib.Acts desk F.out w x.out v S.out world.out spare.out y.out R.out b.out n.out P) :
    Comes lib.on handed (desk, w, v, P) (lib.acting desk F w x v S world spare y R b n P h) spare.out.toNat :=
  jumps.acting (onBare.with ⟨rfl, rfl⟩ lib.base lib.text) (show 4 ≤ 8 by decide) desk F w x v S world spare y R b n P h

end LeanLean.Arm
