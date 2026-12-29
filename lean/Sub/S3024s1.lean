import Mathlib
import Audit.A3024
import Audit.A3024s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3024s1

open Audit.A3024 Audit.A3024s1

noncomputable def planeMap : EuclideanSpace ℝ (Fin 2) ≃ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun p := pt2 p.1 p.2
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

theorem plane_metric (p q : EuclideanSpace ℝ (Fin 2)) :
    Real.sqrt (((planeMap p).1 - (planeMap q).1) ^ 2 +
      ((planeMap p).2 - (planeMap q).2) ^ 2) = dist p q := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  rfl

theorem solution : Audit.A3024.claim_1 ↔ Audit.A3024s1.claim_1 := by
  constructor
  · intro h
    rintro ⟨f, hf⟩
    refine h ⟨fun p => f (planeMap p), ?_⟩
    intro p q hpq
    exact hf (planeMap p) (planeMap q) ((plane_metric p q).trans hpq)
  · intro h
    rintro ⟨c, hc⟩
    refine h ⟨fun p => c (planeMap.symm p), ?_⟩
    intro p q hpq
    apply hc
    rw [← plane_metric, planeMap.apply_symm_apply, planeMap.apply_symm_apply]
    exact hpq

end Sub.S3024s1
