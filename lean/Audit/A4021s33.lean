import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s33

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) *
    (Complex.Gamma s * Complex.Gamma (1 / (lam : ℂ) - s) / Complex.Gamma (1 / (lam : ℂ)))

def notPole (lam : ℝ) (z : ℂ) : Prop :=
  (∀ n : ℕ, z ≠ -(n : ℂ)) ∧ (∀ n : ℕ, z ≠ 1 / (lam : ℂ) + (n : ℂ))

def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ s : ℂ, notPole lam s →
      (lam : ℂ) ^ (-s) * degGamma lam s =
        (lam : ℂ) ^ (-(1 / (lam : ℂ) - s)) * degGamma lam (1 / (lam : ℂ) - s)

end Audit.A4021s33
