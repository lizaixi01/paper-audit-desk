import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s2

def isPlaneLine (ℓ : Set (Fin 2 → ℝ)) : Prop :=
  ∃ p v : Fin 2 → ℝ, v ≠ 0 ∧ ℓ = Set.range (fun t : ℝ => p + t • v)

def richPlanePoints (lines : Finset (Set (Fin 2 → ℝ))) (k : ℕ) : Set (Fin 2 → ℝ) :=
  {p | k ≤ Set.ncard {ℓ : Set (Fin 2 → ℝ) | ℓ ∈ lines ∧ p ∈ ℓ}}

-- Theorems 1.4 (p. 3) and 4.6 (p. 22) give no explicit lower bound on k.
-- Read k as a positive integer here. A single line gives infinitely many
-- points for k = 1. The usual restriction k ≥ 2 would exclude that case.
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ lines : Finset (Set (Fin 2 → ℝ)), (∀ ℓ ∈ lines, isPlaneLine ℓ) →
    ∀ k : ℕ, 1 ≤ k →
      (richPlanePoints lines k).Finite ∧
      ((richPlanePoints lines k).ncard : ℝ) ≤
        C * ((lines.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (lines.card : ℝ) / (k : ℝ))

end Audit.A4888s2
