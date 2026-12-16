import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s7

noncomputable def paperMu (ε₀ : ℝ) : ℝ := 1 / 4 - ε₀ / 100

noncomputable def paperF (n : ℕ) (p : ℕ) [Fact p.Prime] (a : Fin n → ZMod p)
    (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n,
    Real.sqrt ((1 + Real.cos (2 * Real.pi * ((a j).val : ℝ) * (ξ.val : ℝ) / (p : ℝ))) / 2)

noncomputable def paperG (n : ℕ) (p : ℕ) [Fact p.Prime] (μ : ℝ)
    (a : Fin n → ZMod p) (ξ : ZMod p) : ℝ :=
  ∏ j : Fin n,
    ((1 - μ) + μ * Real.cos (2 * Real.pi * ((a j).val : ℝ) * (ξ.val : ℝ) / (p : ℝ)))

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (p : ℕ) [Fact p.Prime] (ε₀ : ℝ) (d : ℕ)
    (a : Fin n → ZMod p),
    2 ≤ n →
    0 < ε₀ →
    ε₀ < 1 →
    (n : ℝ) ^ ((n : ℝ) / 2) < (p : ℝ) →
    1 ≤ d →
    d ≤ n →
    ∀ ξ : ZMod p,
      paperF n p a ξ ≤
        (paperG n p (paperMu ε₀) a ξ) ^ (1 / (4 * paperMu ε₀))

end Audit.A3562s7
