import Mathlib
import Audit.A3064
import Audit.A3064s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s27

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

private theorem euler_special_value (n : ℕ) (a : ℂ) :
    Audit.A3064.E_neg n 1 a = Audit.A3064s27.E_neg1 n a := by
  unfold Audit.A3064.E_neg Audit.A3064.egf_coeff Audit.A3064.G_E_neg
    Audit.A3064s27.E_neg1
  change factorialCoefficient n
    ((PowerSeries.C (2 : ℂ)⁻¹ * (PowerSeries.C a * exp ℂ + 1)) ^ 1) = _
  rw [pow_one, coefficient_times_constant, one_div]
  have hy := first_sequence_sum n 1 a
  rw [Audit.A3064.y1, Audit.A3064.egf_coeff, Audit.A3064.F_y1] at hy
  rw [Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, one_mul] at hy
  rw [Audit.A3064s27.y₁, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  exact congrArg (fun x : ℂ => (2 : ℂ)⁻¹ * x) hy

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_27 ↔ Audit.A3064s27.claim_1 := by
  have hy : Audit.A3064.y1 = Audit.A3064s27.y₁ := by
    funext n k a
    exact first_sequence_sum n k a
  have he : (fun n => Audit.A3064.E_neg n 1) = Audit.A3064s27.E_neg1 := by
    funext n a
    exact euler_special_value n a
  unfold Audit.A3064.claim_27 Audit.A3064s27.claim_1
  rw [← he, hy]

end Sub.S3064s27
