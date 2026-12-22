import Mathlib
import Audit.A1765

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9389

open Audit.A1765

theorem prove_claim_1 : claim_1 := by
  intro n G H
  classical
  have hequiv : ∀ S : Finset (Fin n),
      agreeAfterDeletion G H S ↔ coversDisagreements G H S := by
    intro S
    constructor
    · intro h u v huv
      by_contra hnot
      push_neg at hnot
      have hiff := h u v hnot.1 hnot.2
      rcases huv with ⟨hG, hH⟩ | ⟨hH, hG⟩
      · exact hH (hiff.mp hG)
      · exact hG (hiff.mpr hH)
    · intro h u v hu hv
      constructor
      · intro hG
        by_contra hH
        rcases h u v (Or.inl ⟨hG, hH⟩) with hmem | hmem
        · exact hu hmem
        · exact hv hmem
      · intro hH
        by_contra hG
        rcases h u v (Or.inr ⟨hH, hG⟩) with hmem | hmem
        · exact hu hmem
        · exact hv hmem
  have hex : ∃ S : Finset (Fin n), agreeAfterDeletion G H S := by
    refine ⟨Finset.univ, ?_⟩
    intro u v hu hv
    exact absurd (Finset.mem_univ u) hu
  obtain ⟨S, hS⟩ := hex
  let T : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun S => agreeAfterDeletion G H S)
  have hT : T.Nonempty := ⟨S, by simp [T, hS]⟩
  obtain ⟨S₀, hS₀T, hmin⟩ :=
    Finset.exists_min_image T Finset.card hT
  have hS₀ : agreeAfterDeletion G H S₀ := by
    simpa [T] using hS₀T
  refine ⟨S₀.card, ⟨⟨S₀, hS₀, rfl⟩, ?_⟩, ⟨⟨S₀, (hequiv S₀).mp hS₀, rfl⟩, ?_⟩⟩
  · intro U hU
    exact hmin U (by simp [T, hU])
  · intro U hU
    exact hmin U (by simp [T, (hequiv U).mpr hU])

end Sub.S9389
