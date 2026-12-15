import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3066s11

def claim_1 : Prop :=
  ∀ (μ₁ μ₂ : ℝ) (a₁ b₁ a₂ b₂ a₁' b₁' a₂' b₂' : ℝ) (D : ℕ) (M : ℝ),
  μ₁ ≠ μ₂ →
  0 < μ₁ → μ₁ < 1 →
  0 < μ₂ → μ₂ < 1 →
  -- Every entry of A is rational with common denominator D and bounded by M
  (∃ (n : ℤ), (μ₁ / (1 - μ₁) : ℝ) = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), (μ₂ / (1 - μ₂) : ℝ) = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), a₁ = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), b₁ = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), a₂ = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), b₂ = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), a₁' = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), b₁' = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), a₂' = (n : ℝ) / (D : ℝ)) →
  (∃ (n : ℤ), b₂' = (n : ℝ) / (D : ℝ)) →
  -- Entries bounded by M (in absolute value)
  |μ₁ / (1 - μ₁)| ≤ M →
  |μ₂ / (1 - μ₂)| ≤ M →
  |a₁| ≤ M → |b₁| ≤ M → |a₂| ≤ M → |b₂| ≤ M →
  |a₁'| ≤ M → |b₁'| ≤ M → |a₂'| ≤ M → |b₂'| ≤ M →
  -- distinct cost functions
  (a₁, b₁, a₂, b₂) ≠ (a₁', b₁', a₂', b₂') →
  D > 0 →
  M > 0 →
  -- For all classifiers with calibration δcal and cost difference δcost
  ∀ (δ_cal δ_cost : ℝ), δ_cal ≥ 0 → δ_cost ≥ 0 →
  ∀ (fp₁ fn₁ fp₂ fn₂ : ℝ),
  0 ≤ fp₁ → fp₁ ≤ 1 →
  0 ≤ fn₁ → fn₁ ≤ 1 →
  0 ≤ fp₂ → fp₂ ≤ 1 →
  0 ≤ fn₂ → fn₂ ≤ 1 →
  -- approximate calibration
  |μ₁ * fn₁ - (1 - μ₁) * fp₁| ≤ 2 * δ_cal →
  |μ₂ * fn₂ - (1 - μ₂) * fp₂| ≤ 2 * δ_cal →
  -- cost difference at most δcost w.r.t. g_t and g'_t
  |a₁ * fp₁ + b₁ * fn₁ - (a₂ * fp₂ + b₂ * fn₂)| ≤ δ_cost →
  |a₁' * fp₁ + b₁' * fn₁ - (a₂' * fp₂ + b₂' * fn₂)| ≤ δ_cost →
  -- conclusion: ∃L depending only on D and M
  ∃ (L : ℝ), ∀ (t : Fin 2),
  (if t = 0 then fp₁ else fp₂) ≤ L * max (max (2 * δ_cal / (1 - μ₁)) (2 * δ_cal / (1 - μ₂))) δ_cost ∧
  (if t = 0 then fn₁ else fn₂) ≤ L * max (max (2 * δ_cal / (1 - μ₁)) (2 * δ_cal / (1 - μ₂))) δ_cost

end Audit.A3066s11
