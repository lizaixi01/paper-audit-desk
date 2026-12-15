import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s8

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, A i j * A j i = if i = j then (1 : ℝ) else 0) →
    Real.sqrt (n : ℝ) ≤ (Matrix.rank A : ℝ)

end Audit.A2883s8
