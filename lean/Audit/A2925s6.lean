import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2925s6

def HasRedEll3 {n : ℕ} (c : EuclideanSpace ℝ (Fin n) → Bool) : Prop :=
  ∃ x v : EuclideanSpace ℝ (Fin n),
    v ≠ 0 ∧ ‖v‖ = 1 ∧
      c x = false ∧ c (x + v) = false ∧ c (x + (2 : ℝ) • v) = false

def HasBlueTranslateOfEveryTwoPointConfiguration {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n) → Bool) : Prop :=
  ∀ a b : EuclideanSpace ℝ (Fin n),
    ∃ t : EuclideanSpace ℝ (Fin n), c (t + a) = true ∧ c (t + b) = true

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ c : EuclideanSpace ℝ (Fin n) → Bool,
    HasRedEll3 c ∨ HasBlueTranslateOfEveryTwoPointConfiguration c

end Audit.A2925s6
