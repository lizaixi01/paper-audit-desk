import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2925s4

def IsTriangleSides (a b c : ℝ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

def HasMonoABC (n : ℕ) (coloring : EuclideanSpace ℝ (Fin n) → Bool) (a b c : ℝ) : Prop :=
  ∃ x y z : EuclideanSpace ℝ (Fin n),
    coloring x = coloring y ∧
    coloring y = coloring z ∧
    dist x y = a ∧
    dist x z = b ∧
    dist y z = c

def HasMonoEquilateral (n : ℕ) (coloring : EuclideanSpace ℝ (Fin n) → Bool) (s : ℝ) : Prop :=
  0 < s ∧ ∃ x y z : EuclideanSpace ℝ (Fin n),
    coloring x = coloring y ∧
    coloring y = coloring z ∧
    dist x y = s ∧
    dist x z = s ∧
    dist y z = s

def claim_1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (a b c : ℝ), IsTriangleSides a b c →
      ∀ (coloring : EuclideanSpace ℝ (Fin n) → Bool),
        HasMonoABC n coloring a b c ↔
          (HasMonoEquilateral n coloring a ∨
           HasMonoEquilateral n coloring b ∨
           HasMonoEquilateral n coloring c)

end Audit.A2925s4
