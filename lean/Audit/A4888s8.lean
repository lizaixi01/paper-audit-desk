import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4888s8

def isLine3 (ℓ : Set (Fin 3 → ℝ)) : Prop :=
  ∃ p v : Fin 3 → ℝ, (∃ i, v i ≠ 0) ∧
    ℓ = {x | ∃ t : ℝ, ∀ i, x i = p i + t * v i}

def planeBound3 (L : Finset (Set (Fin 3 → ℝ))) (B : ℝ) : Prop :=
  ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) →
    ({ℓ | ℓ ∈ L ∧ ∀ x ∈ ℓ, a * x 0 + b * x 1 + c * x 2 = d}.ncard : ℝ) ≤ B

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (B : ℝ) (L : Finset (Set (Fin 3 → ℝ))) (S : Finset (Fin 3 → ℝ)),
      3 ≤ k → (∀ ℓ ∈ L, isLine3 ℓ) → planeBound3 L B →
      (∀ x ∈ S,
        let m := {ℓ | ℓ ∈ L ∧ x ∈ ℓ}.ncard
        k ≤ m ∧ m ≤ 2 * k) →
      (S.card : ℝ) ≤ C * ((L.card : ℝ) * Real.sqrt (L.card : ℝ) / (k : ℝ) ^ 2 +
        (L.card : ℝ) * B / (k : ℝ) ^ 3 + (L.card : ℝ) / (k : ℝ))

end Audit.A4888s8
