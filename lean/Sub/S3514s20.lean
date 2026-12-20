import Mathlib
import Audit.A3514
import Audit.A3514s20

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s20

open scoped BigOperators

theorem solution : Audit.A3514.claim_20 ↔ Audit.A3514s20.claim_1 := by
  unfold Audit.A3514.claim_20 Audit.A3514s20.claim_1
  have same (m : ℕ) (ω : {p : Fin m × Fin m // p.1 < p.2} → Bool) :
      Audit.A3514s20.counted ω = Audit.A3514.triSet ω := by
    ext s
    simp only [Audit.A3514s20.counted, Audit.A3514.triSet, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨hc,he⟩
      refine ⟨hc,?_⟩
      intro i hi j hj h
      rw [Audit.A3514.epresent, dif_pos h]
      exact he i hi j hj h
    · rintro ⟨hc,he⟩
      refine ⟨hc,?_⟩
      intro i hi j hj h
      have hx := he i hi j hj h
      rwa [Audit.A3514.epresent, dif_pos h] at hx
  constructor
  · intro h m p ω hp
    rw [same]
    exact h m p ω hp
  · intro h m p ω hp
    unfold Audit.A3514.triCount
    rw [← same]
    exact h m p ω hp

end Sub.S3514s20
