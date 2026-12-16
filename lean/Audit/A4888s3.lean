import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s3

def isLine3 (ℓ : Set (Fin 3 → ℝ)) : Prop :=
  ∃ p v : Fin 3 → ℝ, (∃ i, v i ≠ 0) ∧
    ℓ = {x | ∃ t : ℝ, ∀ i, x i = p i + t * v i}

def planeBound3 (L : Finset (Set (Fin 3 → ℝ))) (N : ℕ) : Prop :=
  ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    {ℓ | ℓ ∈ L ∧ ∀ x ∈ ℓ, a * x 0 + b * x 1 + c * x 2 = d}.ncard ≤ N

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N k : ℕ) (L : Finset (Set (Fin 3 → ℝ))),
      L.card = N ^ 2 → (∀ ℓ ∈ L, isLine3 ℓ) → planeBound3 L N →
      3 ≤ k → k ≤ N →
      ∃ S : Finset (Fin 3 → ℝ),
        (∀ x, x ∈ S ↔ k ≤ {ℓ | ℓ ∈ L ∧ x ∈ ℓ}.ncard) ∧
        (S.card : ℝ) < C * (N : ℝ) ^ 3 / (k : ℝ) ^ 2

end Audit.A4888s3
