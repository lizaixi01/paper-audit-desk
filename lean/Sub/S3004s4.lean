import Mathlib
import Audit.A3004
import Audit.A3004s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3004s4

open Audit.A3004 Audit.A3004s4 Finset

private theorem invScale (n : ℕ) :
    ((((1 - (RatFunc.X : RatFunc ℚ)) ^ n : RatFunc ℚ) : LaurentSeries ℚ))⁻¹ =
      ((PowerSeries.invOneSubPow ℚ n).val : LaurentSeries ℚ) := by
  apply inv_eq_of_mul_eq_one_left
  have h : (((1 - (RatFunc.X : RatFunc ℚ)) ^ n : RatFunc ℚ) : LaurentSeries ℚ) =
      ((PowerSeries.invOneSubPow ℚ n).inv : LaurentSeries ℚ) := by
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    simp [RatFunc.coe_X,PowerSeries.coe_X]
  rw [h,← PowerSeries.coe_mul,Units.val_inv,PowerSeries.coe_one]

private theorem shift (n : ℕ) (z : RatFunc ℚ) : ctUni (z / RatFunc.X ^ n) =
    (z : LaurentSeries ℚ).coeff n := by
  unfold ctUni
  rw [div_eq_mul_inv,mul_comm,map_mul,map_inv₀,map_pow,RatFunc.coe_X,HahnSeries.single_pow,
    HahnSeries.inv_single,HahnSeries.coeff_single_mul]
  simp

private theorem ct (n : ℕ) (p : Polynomial ℚ) :
    ctUni (algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
      ((1 - RatFunc.X) ^ (n+1) * RatFunc.X ^ n)) = ctA n p := by
  rw [div_mul_eq_div_div,shift,div_eq_mul_inv,map_mul,map_inv₀,invScale]
  change (((p : RatFunc ℚ) : LaurentSeries ℚ) * _).coeff _ = _
  rw [← RatFunc.coe_coe,← PowerSeries.coe_mul,LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (p : PowerSeries ℚ) * PowerSeries.coeff j (PowerSeries.invOneSubPow ℚ (n+1)).val) n]
  apply sum_congr rfl
  intro i _
  rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,PowerSeries.coeff_mk,Polynomial.coeff_coe,mul_comm]

theorem solution : Audit.A3004.claim_4 ↔ Audit.A3004s4.claim_1 := by
  constructor
  · intro h n p hp he
    rw [← ct n p]
    refine h n p (Polynomial.degree_le_of_natDegree_le hp) (Polynomial.funext ?_)
    intro t
    simp [Polynomial.eval_comp,he]
  · intro h n p hp he
    rw [ct]
    apply h n p (Polynomial.natDegree_le_of_degree_le hp)
    intro t
    simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval t) he

end Sub.S3004s4
