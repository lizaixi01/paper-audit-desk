import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3358s52

def claim_1 : Prop :=
  ∀ (n m : ℕ) (y : Fin n → ℝ) (x : Fin m → Fin n → ℝ)
    (R2bar R2hat : ℕ → ℝ) (rho gammaHat gammaBar : ℕ → ℝ) (k : ℕ),
    (∑ i, y i = 0) →
    (∀ j, ∑ i, x j i = 0) →
    (∀ j, ∑ i, (x j i) ^ 2 = 1) →
    LinearIndependent ℝ x →
    0 < gammaHat k →
    gammaHat k < gammaBar k →
    rho k = gammaHat k / gammaBar k →
    R2bar k - R2hat k = (1 - (rho k) ^ 2) / (rho k * (2 - rho k)) * (R2hat k - R2hat (k - 1))

end Audit.A3358s52
