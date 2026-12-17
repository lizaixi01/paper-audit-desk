import Mathlib
import Audit.A3064
import Audit.A3064s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s6

open PowerSeries

private noncomputable def factorialCoefficient (n : ℕ) : PowerSeries ℂ →ₗ[ℂ] ℂ :=
  (n.factorial : ℂ) • coeff n

private theorem coefficient_times_constant (n : ℕ) (a : ℂ) (p : PowerSeries ℂ) :
    factorialCoefficient n (PowerSeries.C a * p) = a * factorialCoefficient n p := by
  change (n.factorial : ℂ) * coeff n (PowerSeries.C a * p) =
    a * ((n.factorial : ℂ) * coeff n p)
  rw [coeff_C_mul, mul_left_comm]

private theorem coefficient_of_smul (n : ℕ) (a : ℂ) (p : PowerSeries ℂ) :
    factorialCoefficient n (a • p) = a * factorialCoefficient n p :=
  map_smul (factorialCoefficient n) a p

private theorem coefficient_of_exponential (n : ℕ) (a : ℂ) :
    factorialCoefficient n (rescale a (exp ℂ)) = a ^ n := by
  change (n.factorial : ℂ) * coeff n (rescale a (exp ℂ)) = a ^ n
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, one_div,
    mul_left_comm, mul_inv_cancel₀ hn, mul_one]

set_option maxHeartbeats 100000 in
private theorem shifted_exponential_coefficient (n k : ℕ) (a c x : ℂ) :
    factorialCoefficient n
      ((PowerSeries.C a * exp ℂ + PowerSeries.C c) ^ k * rescale x (exp ℂ)) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * c ^ (k - j) * a ^ j * (x + (j : ℂ)) ^ n := by
  rw [add_pow, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_pow, ← map_pow (PowerSeries.C (R := ℂ)),
    ← map_pow (PowerSeries.C (R := ℂ)), exp_pow_eq_rescale_exp,
    ← map_natCast (PowerSeries.C (R := ℂ)),
    mul_right_comm (PowerSeries.C (a ^ j)), ← map_mul,
    mul_right_comm (PowerSeries.C (a ^ j * c ^ (k - j))), ← map_mul,
    mul_assoc, exp_mul_exp_eq_exp_add, coefficient_times_constant,
    coefficient_of_exponential, add_comm (j : ℂ), mul_comm (a ^ j * c ^ (k - j)),
    mul_comm (a ^ j), ← mul_assoc]

private theorem unshifted_exponential_coefficient (n k : ℕ) (a c : ℂ) :
    factorialCoefficient n ((PowerSeries.C a * exp ℂ + PowerSeries.C c) ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * c ^ (k - j) * a ^ j * (j : ℂ) ^ n := by
  have h := shifted_exponential_coefficient n k a c 0
  rw [rescale_zero_apply, constantCoeff_exp, map_one, mul_one] at h
  refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [zero_add]

set_option maxHeartbeats 100000 in
private theorem first_sequence_sum (n k : ℕ) (a : ℂ) :
    Audit.A3064.y1 n k a =
      (k.factorial : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * (j : ℂ) ^ n * a ^ j := by
  unfold Audit.A3064.y1 Audit.A3064.egf_coeff Audit.A3064.F_y1
  change factorialCoefficient n
    ((k.factorial : ℂ)⁻¹ • (PowerSeries.C a * exp ℂ + 1) ^ k) = _
  rw [coefficient_of_smul, ← map_one (PowerSeries.C (R := ℂ)),
    unshifted_exponential_coefficient]
  apply congrArg (fun x : ℂ => (k.factorial : ℂ)⁻¹ * x)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one, mul_right_comm]


private theorem sequence_agrees (n k : ℕ) (a : ℂ) : Audit.A3064.y1 n k a = Audit.A3064s6.y₁ n k a := by
  rw [first_sequence_sum]
  unfold Audit.A3064s6.y₁
  rw [one_div]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_6 ↔ Audit.A3064s6.claim_1 := by
  unfold Audit.A3064.claim_6 Audit.A3064s6.claim_1
  refine forall_congr' (fun n => forall_congr' (fun k => forall_congr' (fun a => imp_congr_right (fun _ => ?_))))
  rw [sequence_agrees (n + 1) k a, sequence_agrees n k a, sequence_agrees n (k - 1) a]

end Sub.S3064s6
