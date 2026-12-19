import Mathlib
import Audit.A1755

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7692

open Audit.A1755

theorem stirlingStep (m k : ℕ) : signedStirling (m+1) (k+1) =
    signedStirling m k - signedStirling m (k+1) * (m : ℚ) := by
  unfold signedStirling
  rw [Finset.prod_range_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
    Polynomial.coeff_mul_C]

theorem stirlingAtZero (m : ℕ) : signedStirling (m+1) 0 = 0 := by
  induction m with
  | zero => simp [signedStirling]
  | succ m ih =>
    unfold signedStirling at *
    rw [Finset.prod_range_succ, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero,
      Polynomial.coeff_mul_C, ih, zero_mul, sub_zero]

-- The recurrence also works above the diagonal. This avoids a boundary term when i = n.
theorem stirlingChains (m k : ℕ) : signedStirling (m+1) (k+1) =
    (-1 : ℚ)^(m+1+(k+1)) * (m.factorial : ℚ) * reciprocalChains m k := by
  induction m generalizing k with
  | zero =>
    cases k <;> simp [signedStirling, reciprocalChains, Polynomial.coeff_X]
  | succ m ih =>
    cases k with
    | zero =>
      rw [stirlingStep, stirlingAtZero, ih, Nat.factorial_succ, reciprocalChains, reciprocalChains]
      push_cast
      simp only [pow_add, pow_one]
      ring
    | succ k =>
      rw [stirlingStep, ih, ih, Nat.factorial_succ]
      conv_rhs => rw [reciprocalChains]
      push_cast
      simp only [pow_add, pow_one]
      field_simp
      ring

theorem prove_claim_1 : Audit.A1755.claim_1 := by
  intro n i hi hin
  cases n with
  | zero => omega
  | succ m =>
    cases i with
    | zero => omega
    | succ k => exact stirlingChains m k

end Sub.S7692
