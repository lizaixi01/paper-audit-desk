import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3331s33

noncomputable def degenerateGamma (lam : ℝ) (s : ℂ) : ℂ :=
  (lam : ℂ) ^ (-s) * Complex.Gamma s * Complex.Gamma ((lam : ℂ)⁻¹ - s) /
    Complex.Gamma (lam : ℂ)⁻¹

noncomputable def claim_1 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ s : ℂ, 0 < s.re → s.re < 1 / lam →
      (lam : ℂ) ^ (-s) * degenerateGamma lam s =
        (lam : ℂ) ^ (-((lam : ℂ)⁻¹ - s)) *
          degenerateGamma lam ((lam : ℂ)⁻¹ - s)

end Audit.A3331s33
