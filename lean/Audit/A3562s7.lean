import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s7

noncomputable def spectrumF (n : ℕ) (p : ℕ) (a : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n,
    Real.sqrt ((1 / 2 : ℝ) + (1 / 2 : ℝ) *
      Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))

noncomputable def spectrumG (n : ℕ) (p : ℕ) (μ : ℝ) (a : Fin n → ZMod p)
    (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n,
    ((1 - μ) + μ *
      Real.cos (2 * Real.pi * ((a j * ξ).val : ℝ) / (p : ℝ)))

def claim_1 : Prop :=
  ∀ (n p : ℕ) (μ : ℝ) (a : Fin n → ZMod p) (ξ : ZMod p),
    spectrumF n p a ξ ≤ (spectrumG n p μ a ξ) ^ (1 / (4 * μ))

end Audit.A3562s7
