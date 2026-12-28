import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s16

open scoped Classical

def bernoulliSubsetProbability {α : Type*} [DecidableEq α] (X : Finset α) (p : ℝ) (A : Finset α) : ℝ :=
  p ^ A.card * (1 - p) ^ (X.card - A.card)

def claim_1 : Prop :=
  ∀ {α : Type*} [DecidableEq α] (X : Finset α) (p δ : ℝ),
    0 < p → p ≤ 1 → 0 < δ → δ ≤ (1 / 2 : ℝ) →
    (∑ A ∈ X.powerset,
      if |(A.card : ℝ) - p * (X.card : ℝ)| ≥ δ * p * (X.card : ℝ)
      then bernoulliSubsetProbability X p A else (0 : ℝ))
    ≤ (2 : ℝ) * Real.exp (-(δ ^ 2 * p * (X.card : ℝ) / 4))

end Audit.A3450s16
