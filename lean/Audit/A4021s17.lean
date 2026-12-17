import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s17

noncomputable def expDeg (lam t : ℝ) : ℝ :=
  Real.rpow (1 + lam * t) (1 / lam)

noncomputable def logDeg (lam t : ℝ) : ℝ :=
  (Real.rpow t lam - 1) / lam

def claim_1 : Prop :=
  (∀ x t : ℂ,
    Filter.Tendsto
      (fun lam : ℝ => Complex.cpow (1 + (lam : ℂ) * t) (x / (lam : ℂ)))
      (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (Complex.exp (x * t)))) ∧
  ∀ lam : ℝ, lam ≠ 0 →
    (∀ t : ℝ, 0 < 1 + lam * t →
      0 < expDeg lam t ∧
      (expDeg lam t : ℂ) = Complex.cpow (1 + (lam : ℂ) * t) (1 / (lam : ℂ)) ∧
      logDeg lam (expDeg lam t) = t) ∧
    (∀ t : ℝ, 0 < t →
      0 < 1 + lam * logDeg lam t ∧
      expDeg lam (logDeg lam t) = t)

end Audit.A4021s17
