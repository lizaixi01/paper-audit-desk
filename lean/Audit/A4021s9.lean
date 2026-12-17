import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4021s9

noncomputable def gammaLambda (lam : ℝ) (s : ℂ) : ℂ :=
  Complex.cpow (lam : ℂ) (-s) * Complex.Gamma s *
    Complex.Gamma (((1 / lam : ℝ) : ℂ) - s) / Complex.Gamma (((1 / lam : ℝ) : ℂ))

noncomputable def oneFall (lam : ℝ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (1 - (i : ℂ) * lam)

def claim_1 : Prop :=
  ∀ (lam : ℝ), 0 < lam → lam < 1 →
    ∀ k : ℕ, 0 < k →
      (oneFall lam (k + 1)) ≠ 0 →
      gammaLambda lam (k : ℂ) = Complex.Gamma (k : ℂ) / oneFall lam (k + 1)

end Audit.A4021s9
