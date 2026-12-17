import Mathlib
import Audit.A3064
import Audit.A3064s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s18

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

private theorem exponential_power (a : ℂ) (k : ℕ) :
    (rescale a (exp ℂ)) ^ k = rescale ((k : ℂ) * a) (exp ℂ) := by
  rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale]

private theorem constant_exponential_power (a b : ℂ) (k : ℕ) :
    (PowerSeries.C a * rescale b (exp ℂ)) ^ k =
      PowerSeries.C (a ^ k) * rescale ((k : ℂ) * b) (exp ℂ) := by
  rw [mul_pow, map_pow, exponential_power]

set_option maxHeartbeats 100000 in
private theorem coefficient_of_two_exponentials (n k : ℕ) (a b u v : ℂ) :
    factorialCoefficient n
      ((PowerSeries.C a * rescale u (exp ℂ) + PowerSeries.C b * rescale v (exp ℂ)) ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * a ^ j * b ^ (k - j) * ((j : ℂ) * u + ((k - j : ℕ) : ℂ) * v) ^ n := by
  rw [add_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [constant_exponential_power, constant_exponential_power, mul_mul_mul_comm,
    ← map_mul, exp_mul_exp_eq_exp_add, ← map_natCast (PowerSeries.C (R := ℂ)),
    mul_right_comm (PowerSeries.C (a ^ j * b ^ (k - j))), ← map_mul,
    coefficient_times_constant, coefficient_of_exponential, mul_comm (a ^ j * b ^ (k - j)),
    ← mul_assoc]

set_option maxHeartbeats 100000 in
private theorem coefficient_of_power_plus_constant (n k : ℕ) (p : PowerSeries ℂ) (a : ℂ) :
    factorialCoefficient n ((p + PowerSeries.C a) ^ k) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℂ) * a ^ (k - j) * factorialCoefficient n (p ^ j) := by
  rw [add_pow, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow (PowerSeries.C (R := ℂ)), ← map_natCast (PowerSeries.C (R := ℂ)),
    mul_comm (p ^ j), mul_right_comm (PowerSeries.C (a ^ (k - j))), ← map_mul,
    coefficient_times_constant, mul_comm (a ^ (k - j))]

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

set_option maxHeartbeats 100000 in
private theorem lucas_coefficients (a b : ℝ) (k n : ℕ) :
    Audit.A3064.L_nk n k (a : ℂ) (b : ℂ) = (Audit.A3064s18.lucasOrder a b k n : ℂ) := by
  unfold Audit.A3064.L_nk Audit.A3064.egf_coeff Audit.A3064.F_L Audit.A3064s18.lucasOrder
  change factorialCoefficient n ((rescale (a : ℂ) (exp ℂ) + rescale (b : ℂ) (exp ℂ)) ^ k) =
    Complex.ofRealHom (∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * ((j : ℝ) * a + ((k : ℝ) - (j : ℝ)) * b) ^ n)
  have h := coefficient_of_two_exponentials n k 1 1 (a : ℂ) (b : ℂ)
  rw [map_one, one_mul, one_mul] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : Complex.ofRealHom ((k : ℝ) - (j : ℝ)) = ((k - j : ℕ) : ℂ) := by
    rw [map_sub, map_natCast, map_natCast, Nat.cast_sub hj']
  rw [one_pow, mul_one, one_pow, mul_one, map_mul, map_natCast, map_pow,
    map_add, map_mul, map_mul, map_natCast, he] <;> rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_18 ↔ Audit.A3064s18.claim_1 := by
  have hy : Audit.A3064.y1 = Audit.A3064s18.y1 := by
    funext n k a
    rw [Audit.A3064s18.y1, one_div]
    exact first_sequence_sum n k a
  have hf : Audit.A3064.fib_int = fun n a b => Audit.A3064s18.fibSeq a b n := rfl
  unfold Audit.A3064.claim_18 Audit.A3064s18.claim_1
  rw [hy, hf]
  constructor
  · intro h a b c h1 h2 h3 h4 n k
    rw [← lucas_coefficients]
    exact h a b c h1 h2 h3 h4 n k
  · intro h a b c h1 h2 h3 h4 n k
    rw [lucas_coefficients]
    exact h a b c h1 h2 h3 h4 n k

end Sub.S3064s18
