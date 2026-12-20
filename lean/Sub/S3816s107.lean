import Mathlib
import Audit.A3816
import Audit.A3816s107

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s107

open scoped BigOperators

theorem solution : Audit.A3816.claim_107 ↔ Audit.A3816s107.claim_1 := by
  unfold Audit.A3816.claim_107 Audit.A3816s107.claim_1
  unfold Audit.A3816.hlPrintedMatrixRelativeDistanceCondition
  have eq (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
      (A : V ≃L[ℂ] V) :
      Audit.A3816s107.singularDistances A = Audit.A3816.hlMatrixSingularDistances A := by
    ext d
    change (∃ B : V →L[ℂ] V, ¬ Function.Injective B ∧ d=‖A.toContinuousLinearMap-B‖) ↔
      ∃ B : V →L[ℂ] V, (∃ x : V, x≠0 ∧ B x=0) ∧ d=‖A.toContinuousLinearMap-B‖
    constructor
    · rintro ⟨B,hB,hd⟩
      obtain ⟨x,y,hxy,hne⟩ := Function.not_injective_iff.mp hB
      exact ⟨B,⟨x-y,sub_ne_zero.mpr hne,by rw [map_sub,hxy,sub_self]⟩,hd⟩
    · rintro ⟨B,⟨x,hx,hBx⟩,hd⟩
      refine ⟨B,?_ ,hd⟩
      exact Function.not_injective_iff.mpr ⟨x,0,by rw [hBx,map_zero],hx⟩
  constructor
  · intro h V HV IV FV NV A
    rw [eq]
    exact h V A
  · intro h V HV IV FV NV A
    rw [← eq]
    exact h V A

end Sub.S3816s107
