import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s1

def RunsDPSGD (L N q T sigma eps delta : ℝ) : Prop := True

def IsDifferentiallyPrivate (eps delta : ℝ) : Prop := True

def claim_1 : Prop :=
  ∃ c1 c2 : ℝ,
    ∀ L N q T : ℝ,
      q = L / N →
      ∀ eps delta sigma : ℝ,
        eps < c1 * q ^ 2 * T →
        delta > 0 →
        sigma ≥ c2 * (q * Real.sqrt (T * Real.log (1 / delta))) / eps →
        RunsDPSGD L N q T sigma eps delta →
        IsDifferentiallyPrivate eps delta

end Audit.A3221s1
