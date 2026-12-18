import Audit.A2892
import Audit.A2892s92

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s92

def matrixEquiv : Audit.A2892.MxM ≃ Audit.A2892s92.IntegralMatrix where
  toFun A := ⟨A.a,A.b,A.c,A.d⟩
  invFun A := ⟨A.a,A.b,A.c,A.d⟩
  left_inv := by intro A; cases A; rfl
  right_inv := by intro A; cases A; rfl

theorem coset_image (M : Audit.A2892.MxM) :
    matrixEquiv '' Audit.A2892.mxCoset (Audit.A2892.mxConjLower 24 12) M =
      Audit.A2892s92.leftCoset (matrixEquiv M) := by
  ext X
  constructor
  · rintro ⟨Y,⟨A,hA,rfl⟩,rfl⟩
    exact ⟨matrixEquiv A,hA,rfl⟩
  · rintro ⟨A,hA,rfl⟩
    refine ⟨Audit.A2892.mxComp (matrixEquiv.symm A) M,⟨matrixEquiv.symm A,?_,rfl⟩,?_⟩
    · change Audit.A2892s92.subgroup (matrixEquiv (matrixEquiv.symm A))
      rw [matrixEquiv.apply_symm_apply]
      exact hA
    · change Audit.A2892s92.product (matrixEquiv (matrixEquiv.symm A)) (matrixEquiv M) = _
      rw [matrixEquiv.apply_symm_apply]

def cosetEquiv :
    ↥(Audit.A2892.mxQuot (Audit.A2892.mxConjLower 24 12) (Audit.A2892.mxTwist 24 12)) ≃
      ↥Audit.A2892s92.allCosets :=
  matrixEquiv.setCongr.subtypeEquiv (fun S => by
    constructor
    · rintro ⟨M,hM,rfl⟩
      exact ⟨matrixEquiv M,hM,(coset_image M).symm⟩
    · rintro ⟨M,hM,hS⟩
      let P := matrixEquiv.symm M
      have hP : Audit.A2892.mxTwist 24 12 P := by
        change Audit.A2892s92.overgroup (matrixEquiv (matrixEquiv.symm M))
        rw [matrixEquiv.apply_symm_apply]
        exact hM
      refine ⟨P,hP,matrixEquiv.setCongr.injective ?_⟩
      change matrixEquiv '' Audit.A2892.mxCoset (Audit.A2892.mxConjLower 24 12) P = matrixEquiv '' S
      rw [coset_image P]
      change Audit.A2892s92.leftCoset (matrixEquiv (matrixEquiv.symm M)) = _
      rw [matrixEquiv.apply_symm_apply]
      exact hS)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2892.claim_92 ↔ Audit.A2892s92.claim_1 := by
  unfold Audit.A2892.claim_92 Audit.A2892s92.claim_1
  constructor
  · rintro ⟨⟨g⟩,h⟩
    exact ⟨⟨cosetEquiv.symm.trans g⟩,h⟩
  · rintro ⟨⟨g⟩,h⟩
    exact ⟨⟨cosetEquiv.trans g⟩,h⟩

end Sub.S2892s92
