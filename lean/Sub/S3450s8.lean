import Mathlib
import Audit.A3450
import Audit.A3450s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3450s8

open Audit.A3450 Audit.A3450s8

private theorem bounded {X : Type} [Fintype X] (Φ : Set (X → ℝ)) :
    Bornology.IsBounded Φ ↔ boundedRealFamily Φ := by
  constructor
  · intro hb
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro f hf x
    rw [← Real.norm_eq_abs]
    exact le_trans (norm_le_pi_norm f x) ((hC f hf).trans (le_max_right _ _))
  · rintro ⟨C, hC, h⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    intro f hf
    apply (pi_norm_le_iff_of_nonneg hC).mpr
    intro x
    rw [Real.norm_eq_abs]
    exact h f hf x

theorem solution : Audit.A3450.claim_8 ↔ Audit.A3450s8.claim_1 := by
  constructor
  · intro h X _ _ Φ ψ hb hs
    rw [Set.image_neg_eq_neg]
    exact h X Φ ((bounded Φ).mpr hb) hs ψ
  · intro h X _ _ Φ hb hs ψ
    have he := h X Φ ψ ((bounded Φ).mp hb) hs
    rw [Set.image_neg_eq_neg] at he
    exact he

end Sub.S3450s8
