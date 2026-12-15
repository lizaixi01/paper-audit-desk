import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s6

noncomputable def dotProduct {N : ℕ} (x y : Fin N → ZMod 3) : ZMod 3 :=
  ∑ i, x i * y i

def affineHyperplane {N : ℕ} (x : Fin N → ZMod 3) : Set (Fin N → ZMod 3) :=
  {y | dotProduct x y = 0}

noncomputable def paperExpression {N : ℕ} (x : Fin 4 → Fin N → ZMod 3) : ℝ :=
  ∑ y : Fin N → ZMod 3,
    ∏ α : Fin 4,
      ((@ite ℝ (y ∈ affineHyperplane (x α)) (Classical.propDecidable _)
        (1 : ℝ) (0 : ℝ)) - 1 / 3)

def signedVanishingCondition {N : ℕ} (x : Fin 4 → Fin N → ZMod 3) : Prop :=
  ∃ s : Fin 4 → ZMod 3,
    (∀ α, s α ≠ 0) ∧
      (∑ α, s α • x α) = 0

def claim_1 : Prop :=
  ∀ (N : ℕ) (x : Fin 4 → Fin N → ZMod 3),
    (∀ α, x α ≠ 0) →
    (∃ C : ℝ, C > 0 ∧ |paperExpression x| ≤ C * (3 : ℝ) ^ N) ∧
    (paperExpression x ≠ 0 → signedVanishingCondition x)

end Audit.A3490s6
