import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s33

/-- Degenerate gamma function, as in (2.1): Γ_λ(s) = λ^{-s} Γ(s) Γ(1/λ - s) / Γ(1/λ). -/
noncomputable def degGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma ((1 : ℂ) / lam - s) / Complex.Gamma ((1 : ℂ) / lam)

noncomputable def claim_1 : Prop :=
  ∀ lam : ℝ,
    0 < lam → lam < 1 →
      ∀ s : ℂ,
        0 < s.re → s.re < 1 / (lam : ℝ) →
          (lam : ℂ) ^ (-s) * degGamma lam s
            = (lam : ℂ) ^ (-((1 : ℂ) / lam - s)) * degGamma lam ((1 : ℂ) / lam - s)

end Audit.A3331s33
