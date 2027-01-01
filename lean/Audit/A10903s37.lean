import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s37

def latticeNet (m : ℕ) (Delta : ℝ) : Set (Fin m → ℝ) :=
  { x | (∃ z : Fin m → ℤ, ∀ i : Fin m, x i = (Delta / Real.sqrt (m : ℝ)) * (z i : ℝ)) ∧
      ∑ i : Fin m, x i ^ 2 ≤ 1 }

def claim_1 : Prop :=
  ∀ (m : ℕ) (Delta : ℝ), 0 < m → 0 < Delta → Delta ≤ 1 →
    ((latticeNet m Delta).ncard : ℝ) ≤ (10 / Delta) ^ m

end Audit.A10903s37
