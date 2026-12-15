import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2925s6

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ coloring : EuclideanSpace ℝ (Fin n) → Bool,
    (∃ p d : EuclideanSpace ℝ (Fin n), ‖d‖ = 1 ∧
      coloring p = false ∧ coloring (p + d) = false ∧ coloring (p + d + d) = false) ∨
    (∀ a b : EuclideanSpace ℝ (Fin n), ∃ t : EuclideanSpace ℝ (Fin n),
      coloring (t + a) = true ∧ coloring (t + b) = true)

end Audit.A2925s6
