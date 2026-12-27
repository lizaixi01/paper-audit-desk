import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2925s5

def HasMonochromaticCongruentTriangleCopy
    (n : ℕ) (a b c : ℝ) : Prop :=
  ∀ coloring : EuclideanSpace ℝ (Fin n) → Fin 2,
    ∃ color : Fin 2, ∃ p q r : EuclideanSpace ℝ (Fin n),
      coloring p = color ∧ coloring q = color ∧ coloring r = color ∧
        dist p q = a ∧ dist q r = b ∧ dist r p = c

def claim_1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ α : ℝ, 0 < α → ∀ x : ℝ, 1 ≤ x ∧ x ≤ 3 →
    HasMonochromaticCongruentTriangleCopy n α (2 * α) (x * α)

end Audit.A2925s5
