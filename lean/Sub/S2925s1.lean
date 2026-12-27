import Mathlib
import Audit.A2925
import Audit.A2925s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2925s1

theorem solution : Audit.A2925.claim_1 ↔ Audit.A2925s1.claim_1 := by
  unfold Audit.A2925.claim_1 Audit.A2925s1.claim_1
  refine (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).forall_congr ?_
  intro c
  unfold Audit.A2925.eapAP Audit.A2925s1.IsMonochromaticUnitThreeProgression
  refine exists_congr fun x => exists_congr fun v => ?_
  rw [two_smul ℝ, ← add_assoc]
  constructor
  · rintro ⟨hv, h₁, h₂⟩
    exact ⟨hv, congrArg finTwoEquiv.symm h₁, congrArg finTwoEquiv.symm (h₁.trans h₂)⟩
  · rintro ⟨hv, h₁, h₂⟩
    exact ⟨hv, finTwoEquiv.symm.injective h₁, finTwoEquiv.symm.injective (h₁.symm.trans h₂)⟩

end Sub.S2925s1
