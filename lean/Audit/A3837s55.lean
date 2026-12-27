import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3837s55

noncomputable def g_A1 (Delta lam x : ℝ) : ℝ :=
  Real.rpow (Delta * lam + 1) ((Delta - 1) / Delta) *
      Real.rpow (x * lam + 1) (1 / x) + lam -
    Real.rpow ((Delta + 1) * lam + 1) (Delta / (Delta + 1)) *
      Real.rpow ((x + 1) * lam + 1) (1 / (x + 1))

noncomputable def gDeriv_A1 (Delta lam x : ℝ) : ℝ :=
  (Real.rpow (Delta * lam + 1) ((Delta - 1) / Delta) /
      Real.rpow (x * lam + 1) ((x - 1) / x)) *
      (lam / x - ((x * lam + 1) * Real.log (x * lam + 1)) / x ^ 2) -
    (Real.rpow ((Delta + 1) * lam + 1) (Delta / (Delta + 1)) /
      Real.rpow ((x + 1) * lam + 1) (x / (x + 1))) *
      (lam / (x + 1) -
        (((x + 1) * lam + 1) * Real.log ((x + 1) * lam + 1)) /
          (x + 1) ^ 2)

noncomputable def logExpr_A1 (lam x : ℝ) : ℝ :=
  ((x * lam + 1) * Real.log (x * lam + 1)) / x ^ 2 - lam / x

noncomputable def h_A1 (y : ℝ) : ℝ :=
  (y + 2) * Real.log (y + 1) - 2 * y

def claim_1 : Prop :=
  (∀ (Delta lam x : ℝ), 1 ≤ Delta → 0 < lam → 0 < x → x < Delta →
    deriv (fun t : ℝ => g_A1 Delta lam t) x = gDeriv_A1 Delta lam x ∧
    deriv (fun t : ℝ => g_A1 Delta lam t) x < 0) ∧
  (∀ (lam x : ℝ), 0 < lam → 0 < x →
    logExpr_A1 lam x > 0 ∧ logExpr_A1 lam (x + 1) > 0) ∧
  (∀ y : ℝ, 0 < y →
    (y + 1) * Real.log (y + 1) - y > 0 ∧
    Real.log (1 / (y + 1)) < 1 / (y + 1) - 1 ∧
    (((y + 1) * Real.log (y + 1) - y > 0) ↔
      (Real.log (1 / (y + 1)) < 1 / (y + 1) - 1))) ∧
  (∀ y : ℝ, 0 ≤ y →
    h_A1 y ≥ 0 ∧
    deriv h_A1 y = (y + 2) / (y + 1) + Real.log (y + 1) - 2 ∧
    deriv h_A1 y = 1 / (y + 1) - 1 - Real.log (1 / (y + 1)) ∧
    deriv h_A1 y ≥ 0) ∧
  h_A1 0 = 0

end Audit.A3837s55
