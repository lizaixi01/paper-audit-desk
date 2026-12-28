import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s3

noncomputable def h (lam : ℝ) : ℝ → ℝ :=
  fun t : ℝ => ((t * lam + 1) * Real.log (t * lam + 1)) / t ^ 2 - lam / t

noncomputable def hDeriv (lam x : ℝ) : ℝ :=
  (2 * lam * x - (lam * x + 2) * Real.log (lam * x + 1)) / x ^ 3

def claim_1 : Prop :=
  ∀ (Delta lam x : ℝ), 1 ≤ Delta → 0 < lam → 0 < x → x < Delta →
    h lam x ≥ h lam (x + 1) ∧
    HasDerivAt (h lam) (hDeriv lam x) x ∧
    hDeriv lam x ≤ 0

end Audit.A3805s3
