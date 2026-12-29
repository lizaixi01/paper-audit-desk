import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s20

open scoped Interval

noncomputable def tauOfRate (rate : ℝ) : ℝ :=
  rate⁻¹

noncomputable def modeTravelTime (tau s u0 uf : ℝ) : ℝ :=
  tau * ∫ u in u0..uf, (2 * u * (s - u))⁻¹

def claim_1 : Prop :=
  ∀ (rate s u0 uf : ℝ),
    0 < rate →
    0 < s →
    0 < u0 →
    u0 < s →
    0 < uf →
    uf < s →
      modeTravelTime (tauOfRate rate) s u0 uf =
        tauOfRate rate / (2 * s) *
          Real.log (uf * (s - u0) / (u0 * (s - uf)))

end Audit.A10265s20
