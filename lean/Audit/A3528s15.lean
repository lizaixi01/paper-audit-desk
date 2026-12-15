import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3528s15

def feasibleCover (n r c : ℕ) : Prop :=
  2 ≤ n ∧ 2 ≤ r ∧ 1 ≤ c ∧
  ((r : ℤ) - 1) * (c : ℤ) < (n : ℤ) - 1 ∧
  (c : ℤ) ≤ (n : ℤ) - 2 ∧
  ∃ (ρ σ : ℝ) (m₁ m₂ : ℕ),
    0 < m₁ ∧ 0 < m₂ ∧ σ < 0 ∧ 0 < ρ ∧
    ρ + σ = (n : ℝ) - (r : ℝ) * (c : ℝ) - 2 ∧
    ρ * σ = -((n : ℝ) - 1) ∧
    m₁ + m₂ = n * (r - 1) ∧
    (m₁ : ℝ) * ρ + (m₂ : ℝ) * σ = 0

def claim_1 : Prop :=
  ∀ (r : ℕ) (δ : ℤ), δ ≠ -2 → δ ≠ 0 → δ ≠ 2 →
    {p : ℕ × ℕ | feasibleCover p.1 r p.2 ∧ (p.1 : ℤ) - (r : ℤ) * (p.2 : ℤ) - 2 = δ}.Finite

end Audit.A3528s15
