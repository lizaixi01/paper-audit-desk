import Mathlib
import Audit.A3064
import Audit.A3064s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s19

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
private theorem second_sequence_sum (n k : ℕ) (a : ℂ) (ha : a ≠ 0) :
    Audit.A3064.y2 n k a = Audit.A3064s19.y2 n k a := by
  unfold Audit.A3064.y2 Audit.A3064.egf_coeff Audit.A3064.F_y2 Audit.A3064s19.y2
  change factorialCoefficient n (((2 * k).factorial : ℂ)⁻¹ •
    (PowerSeries.C a * exp ℂ + PowerSeries.C a⁻¹ * rescale (-1) (exp ℂ) + 2) ^ k) = _
  rw [coefficient_of_smul, one_div, ← map_ofNat (PowerSeries.C (R := ℂ)) 2,
    coefficient_of_power_plus_constant]
  apply congrArg (fun x : ℂ => ((2 * k).factorial : ℂ)⁻¹ * x)
  refine Finset.sum_congr rfl fun j _ => ?_
  apply congrArg (fun x : ℂ => (Nat.choose k j : ℂ) * (2 : ℂ) ^ (k - j) * x)
  have hs : rescale (1 : ℂ) (exp ℂ) = exp ℂ := by
    rw [rescale_one]
    rfl
  have h := coefficient_of_two_exponentials n j a a⁻¹ 1 (-1)
  rw [hs] at h
  rw [h]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hlj : l ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hz : (l : ℤ) - ((j - l : ℕ) : ℤ) = 2 * (l : ℤ) - (j : ℤ) := by
    rw [Int.ofNat_sub hlj, sub_sub_eq_add_sub, ← two_mul]
  have hp : a ^ l * (a⁻¹) ^ (j - l) = a ^ (2 * (l : ℤ) - (j : ℤ)) := by
    rw [← hz, zpow_sub₀ ha, zpow_natCast, zpow_natCast, div_eq_mul_inv, inv_pow]
  have hc : (l : ℂ) * 1 + ((j - l : ℕ) : ℂ) * (-1) =
      ((2 * (l : ℤ) - (j : ℤ)) : ℂ) := by
    rw [mul_one, mul_neg_one, ← sub_eq_add_neg, Nat.cast_sub hlj, sub_sub_eq_add_sub,
      ← two_mul, Int.cast_natCast, Int.cast_natCast]
  rw [mul_assoc (Nat.choose j l : ℂ), hp, hc, mul_right_comm]

private theorem sums_agree_on_reflection (n k : ℕ) (a : ℂ) (ha : a ≠ 0) :
    (∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * (-1 : ℂ) ^ (n - j) *
      Audit.A3064.y2 j k a) =
      ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) * (-1 : ℂ) ^ (n - j) *
        Audit.A3064s19.y2 j k a :=
  Finset.sum_congr rfl fun j _ =>
    congrArg (fun y => (Nat.choose n j : ℂ) * (-1 : ℂ) ^ (n - j) * y)
      (second_sequence_sum j k a ha)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_19 ↔ Audit.A3064s19.claim_1 := by
  unfold Audit.A3064.claim_19 Audit.A3064s19.claim_1
  constructor
  · intro h n k a hk ha
    have h' := h n k a hk ha
    rw [sums_agree_on_reflection n (k - 1) a ha, second_sequence_sum (n + 1) k a ha,
      second_sequence_sum n k a ha, second_sequence_sum n (k - 1) a ha] at h'
    exact h'
  · intro h n k a hk ha
    rw [sums_agree_on_reflection n (k - 1) a ha, second_sequence_sum (n + 1) k a ha,
      second_sequence_sum n k a ha, second_sequence_sum n (k - 1) a ha]
    exact h n k a hk ha

end Sub.S3064s19
