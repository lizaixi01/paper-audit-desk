import Mathlib
import Audit.A3551
import Audit.A3551s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s16

open Audit.A3551s16

private theorem rows {F : Type} {a b q : ℕ} (A : Matrix (Fin a) (Fin q) F)
    (B : Matrix (Fin b) (Fin q) F) : stackRows A B = Matrix.of (Sum.elim A B) := by
  ext i j
  cases i <;> rfl

private theorem locus {F : Type} [Field F] {a b q : ℕ}
    (A : Matrix (Fin a) (Fin q) F) (B : Matrix (Fin b) (Fin q) F) (c : Fin b → F) :
    {x | ∃ w, A.mulVec w = x ∧ B.mulVec w = c} =
    {x | ∃ w, B.mulVec w = c ∧ A.mulVec w = x} := by
  ext x
  exact exists_congr fun _ => and_comm

private theorem translate {F : Type} [Field F] {a : ℕ}
    (s : Set (Fin a → F)) (d : ℕ) (hs : s.Nonempty) :
    IsAffineLinearSpaceOfDim s d ↔
    ∃ S : AffineSubspace F (Fin a → F), (S : Set (Fin a → F)) = s ∧
      Module.finrank F S.direction = d := by
  constructor
  · rintro ⟨x, _, V, hd, h⟩
    refine ⟨AffineSubspace.mk' x V, ?_, ?_⟩
    · ext y
      exact AffineSubspace.mem_mk'.trans (h y).symm
    · rw [AffineSubspace.direction_mk']
      exact hd
  · rintro ⟨S, he, hd⟩
    obtain ⟨x, hx⟩ := hs
    subst s
    exact ⟨x, hx, S.direction, hd,
      fun y => (AffineSubspace.vsub_right_mem_direction_iff_mem (s := S) hx y).symm⟩

theorem solution : Audit.A3551.claim_16 ↔ Audit.A3551s16.claim_1 := by
  constructor
  · intro h a b q F _ A B c hc
    rw [rows, locus]
    apply (translate _ _ ?_).mpr (h F a b q A B c hc)
    obtain ⟨w, hw⟩ := hc
    exact ⟨_, w, hw, rfl⟩
  · intro h F _ a b q A B c hc
    have h' := h a b q F A B c hc
    rw [rows, locus] at h'
    apply (translate _ _ ?_).mp h'
    obtain ⟨w, hw⟩ := hc
    exact ⟨_, w, hw, rfl⟩

end Sub.S3551s16
