import Mathlib
import Audit.A3064
import Audit.A3064s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3064s22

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



private def binomPowerSum {R : Type} [Semiring R] (n r : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : R) * (j : R) ^ r

private theorem map_binomPowerSum {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) (n r : ℕ) :
    f (binomPowerSum n r) = binomPowerSum n r := by
  unfold binomPowerSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_natCast, map_pow, map_natCast]

private theorem real_moment (n r : ℕ) :
    Audit.A3064.moment_Sn n r (1 / 2) = (1 / ((2 : ℝ) ^ n)) * binomPowerSum n r := by
  unfold Audit.A3064.moment_Sn binomPowerSum
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by
    apply sub_eq_iff_eq_add.mpr
    rw [← add_div, show (1 : ℝ) + 1 = 2 from one_add_one_eq_two, div_self two_ne_zero]
  rw [hhalf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have dle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpow : ((1 / 2 : ℝ) ^ j) * ((1 / 2 : ℝ) ^ (n - j)) = 1 / ((2 : ℝ) ^ n) := by
    rw [← pow_add, Nat.add_comm j (n - j), Nat.sub_add_cancel dle, div_pow, one_pow]
  rw [mul_assoc ((Nat.choose n j : ℝ) * (j : ℝ) ^ r), hpow, mul_comm ((Nat.choose n j : ℝ) * (j : ℝ) ^ r)]

set_option maxHeartbeats 100000 in
private theorem sequence_agrees (n r : ℕ) :
    Audit.A3064.y1 r n 1 = (Audit.A3064s22.y1 r n : ℂ) := by
  rw [first_sequence_sum]
  unfold Audit.A3064s22.y1
  change _ = Rat.castHom ℂ ((1 / (n.factorial : ℚ)) * binomPowerSum n r)
  rw [map_mul, map_div₀, map_one, map_natCast, map_binomPowerSum, one_div]
  unfold binomPowerSum
  exact congrArg (fun x : ℂ => (n.factorial : ℂ)⁻¹ * x) (Finset.sum_congr rfl fun j _ => by rw [one_pow, mul_one])

private theorem moment_agrees (n r : ℕ) :
    (Audit.A3064.moment_Sn n r (1 / 2) : ℂ) = (Audit.A3064s22.binomMoment n r : ℂ) := by
  rw [real_moment]
  unfold Audit.A3064s22.binomMoment
  change Complex.ofRealHom ((1 / ((2 : ℝ) ^ n)) * binomPowerSum n r) =
    Rat.castHom ℂ ((1 / ((2 : ℚ) ^ n)) * binomPowerSum n r)
  rw [map_mul, map_mul, map_div₀, map_div₀, map_one, map_one, map_pow, map_pow,
    map_ofNat _ 2, map_ofNat _ 2, map_binomPowerSum, map_binomPowerSum]

private theorem cast_rhs (n r : ℕ) :
    ((((2 : ℚ) ^ n / (n.factorial : ℚ)) * Audit.A3064s22.binomMoment n r : ℚ) : ℂ) =
      ((2 : ℂ) ^ n / (n.factorial : ℂ)) * (Audit.A3064.moment_Sn n r (1 / 2) : ℂ) := by
  change Rat.castHom ℂ _ = _
  rw [map_mul, map_div₀, map_pow, map_ofNat _ 2, map_natCast, moment_agrees] <;> rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3064.claim_22 ↔ Audit.A3064s22.claim_1 := by
  unfold Audit.A3064.claim_22 Audit.A3064s22.claim_1
  constructor
  · intro first n r hn _ hr
    apply Rat.cast_injective (α := ℂ)
    rw [← sequence_agrees n r, cast_rhs]
    exact first n r hn hr
  · intro second n r hn hr
    rw [sequence_agrees n r, ← cast_rhs]
    exact congrArg (fun x : ℚ => (x : ℂ)) (second n r hn ((Nat.zero_lt_succ 0).trans hr) hr)

end Sub.S3064s22
