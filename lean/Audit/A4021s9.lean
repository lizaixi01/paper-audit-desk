import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s9

noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) *
    (Complex.Gamma s * Complex.Gamma (1 / (lam : ℂ) - s) / Complex.Gamma (1 / (lam : ℂ)))

def degFallFac (x : ℂ) (n : ℕ) (lam : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, (x - (j : ℂ) * lam)

def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ k : ℕ, 1 ≤ k →
      degFallFac 1 (k + 1) (lam : ℂ) ≠ 0 ∧
        degGamma lam (k : ℂ) = Complex.Gamma (k : ℂ) / degFallFac 1 (k + 1) (lam : ℂ)

end Audit.A4021s9
