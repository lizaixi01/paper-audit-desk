import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s31

def claim_1 : Prop :=
  ∀ (m : ℕ) (A : Finset ℕ) (c a : ℕ → ℝ) (C AA : ℝ),
    A.Nonempty →
    (∀ j, j ∉ A) →
    C > 0 →
    AA > 0 →
    (∀ j ∈ A, c j = C) →
    (∀ j ∈ A, a j = AA) →
    (∀ j, j ∉ A → |c j| < C) →
    ∃ g j,
      j ∉ A ∧
      0 < g ∧
      IsLeast
        {x : ℝ | ∃ j, j ∉ A ∧
          ((x = (C - c j) / (AA - a j) ∧ 0 < x ∧
            c j - x * a j = C - x * AA) ∨
           (x = (C + c j) / (AA + a j) ∧ 0 < x ∧
            -(c j - x * a j) = C - x * AA))}
        g ∧
      (∀ k, k ∉ A → |c k - g * a k| ≤ C - g * AA)

end Audit.A3651s31
