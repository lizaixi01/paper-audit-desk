import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s23

noncomputable def normalized_f1 (a b c t : ℝ) : ℝ :=
  Real.rpow (a * c / (a + a * c + b)) t *
    Real.rpow ((1 + c) / c) (t - 1)

noncomputable def normalized_f2 (a b c t : ℝ) : ℝ :=
  Real.rpow ((a + b) / (a + a * c + b)) t *
    Real.rpow
      (Real.rpow (a + b) t / (a + Real.rpow (b + 1) t - 1))
      (Real.log (1 + c) / Real.log a)

def claim_1 : Prop :=
  ∀ (a b c t : ℝ), 1 < a → 0 < b → 0 < c → 1 ≤ t →
    normalized_f1 a b c t + normalized_f2 a b c t ≤ 1

end Audit.A3805s23
