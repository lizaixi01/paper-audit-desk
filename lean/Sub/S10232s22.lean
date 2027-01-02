import Mathlib
import Audit.A10232
import Audit.A10232s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10232s22

private lemma c0_eq (δ θ : ℝ) :
    Audit.A10232.Czero δ θ = Audit.A10232s22.c0 δ θ := by
  unfold Audit.A10232.Czero Audit.A10232s22.c0
  ring

private lemma c2_eq (δ θ : ℝ) :
    Audit.A10232.Ctwo δ θ = Audit.A10232s22.c2 δ θ := by
  unfold Audit.A10232.Ctwo Audit.A10232s22.c2
  rw [c0_eq]

private lemma c2_zero :
    Audit.A10232s22.c2 0 0 = Audit.A10232s22.smallValue := by
  unfold Audit.A10232s22.c2 Audit.A10232s22.c0 Audit.A10232s22.smallValue
  ring

theorem solution : Audit.A10232.claim_22 ↔ Audit.A10232s22.claim_1 := by
  unfold Audit.A10232.claim_22 Audit.A10232s22.claim_1
  simp only [c2_eq, ContinuousAt, c2_zero]
  constructor
  · rintro ⟨ht, _, hle⟩
    exact ⟨ht, hle⟩
  · rintro ⟨ht, hle⟩
    exact ⟨ht, rfl, hle⟩

end Sub.S10232s22
