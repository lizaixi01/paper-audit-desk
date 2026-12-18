import Mathlib
import Audit.A1851

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6490

/-
  Proof of Audit.A1851.claim_1 (arXiv:1108.1247):
  A linear path of 2*t + 1 edges cannot be covered by t vertices.
-/

theorem solution : Audit.A1851.claim_1 := by
  intro n t cover edges hcard hadj hmeets
  choose f hf_edge hf_cov using fun k : Fin (t + 1) => hmeets ⟨2 * k.val, by omega⟩
  have hinj : Function.Injective f := by
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hadj.2 ⟨2 * k₁.val, by omega⟩ ⟨2 * k₂.val, by omega⟩ (show 2 * k₁.val + 1 < 2 * k₂.val by omega)
        (f k₁) (hf_edge k₁) (heq ▸ hf_edge k₂)
    · exact hadj.2 ⟨2 * k₂.val, by omega⟩ ⟨2 * k₁.val, by omega⟩ (show 2 * k₂.val + 1 < 2 * k₁.val by omega)
        (f k₂) (hf_edge k₂) (heq.symm ▸ hf_edge k₁)
  have hle : (Finset.univ : Finset (Fin (t + 1))).card ≤ cover.card :=
    Finset.card_le_card_of_injOn f (fun k _ => hf_cov k) (fun k₁ _ k₂ _ h => hinj h)
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  omega

end Sub.S6490
