import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.LinearIndependent.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s1

def jointLine {n : ℕ} (p v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.range fun t : ℝ => p + t • v

def jointPoints {n : ℕ} (lines : Finset (Set (Fin n → ℝ))) : Set (Fin n → ℝ) :=
  {p | ∃ v : Fin n → (Fin n → ℝ), LinearIndependent ℝ v ∧
    ∀ i : Fin n, jointLine p (v i) ∈ lines}

-- Theorem 1.3, p. 2. Retain the printed exponent (n+1)/n.
-- For n = 3 this gives 4/3, whereas p. 4 mentions 3/2.
def claim_1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ C : ℝ, 0 < C ∧
    ∀ lines : Finset (Set (Fin n → ℝ)),
      (∀ ℓ ∈ lines, ∃ p v : Fin n → ℝ, v ≠ 0 ∧ ℓ = jointLine p v) →
      (jointPoints lines).Finite ∧
      ((jointPoints lines).ncard : ℝ) ≤
        C * (lines.card : ℝ) ^ (((n : ℝ) + 1) / (n : ℝ))

end Audit.A4888s1
