import Mathlib
import Audit.A3345
import Audit.A3345s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s7

open Audit.A3345 Audit.A3345s7
open PowerSeries

private theorem geom : (1 + (X : PowerSeries ℤ)) * one_plus_z_inv = 1 := by
  rw [add_mul,one_mul]
  ext n
  cases n with
  | zero => simp [one_plus_z_inv,coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [map_add,coeff_succ_X_mul,one_plus_z_inv,coeff_mk,coeff_mk,coeff_one]
    simp [pow_succ]

private theorem changeZ :
    PowerSeries.map (Int.castRingHom ℚ) paper_z = (X : PowerSeries ℚ) := by
  ext n
  rw [coeff_map,paper_z,coeff_mk,coeff_X]
  simp

private theorem changeInv :
    (PowerSeries.map (Int.castRingHom ℚ) one_plus_z_inv) *
      (PowerSeries.map (Int.castRingHom ℚ) one_plus_z_inv) =
      ((1 + (X : PowerSeries ℚ)) ^ 2)⁻¹ := by
  symm
  apply left_inv_eq_right_inv (PowerSeries.inv_mul_cancel _ (by simp))
  have g := congrArg (PowerSeries.map (Int.castRingHom ℚ)) geom
  rw [map_mul,map_add,map_one,PowerSeries.map_X] at g
  rw [← pow_two,← mul_pow,g,one_pow]

private theorem changeRhs :
    PowerSeries.map (Int.castRingHom ℚ)
      (PowerSeries.mk (fun r : ℕ => if r = 0 then (0 : ℤ) else (-1 : ℤ) ^ (r + 1) * (r : ℤ))) =
      jacGeometricDerivative := by
  ext n
  rw [coeff_map,coeff_mk,jacGeometricDerivative,coeff_mk]
  by_cases h : n = 0 <;> simp [h]

theorem solution : Audit.A3345.claim_7 ↔ Audit.A3345s7.claim_1 := by
  have inj := PowerSeries.map_injective (Int.castRingHom ℚ) (fun _ _ h => Int.cast_injective (α := ℚ) h)
  unfold Audit.A3345s7.claim_1 Audit.A3345.claim_7
  rw [← inj.eq_iff,changeRhs,map_mul,map_mul,changeZ,mul_assoc,changeInv]

end Sub.S3345s7
