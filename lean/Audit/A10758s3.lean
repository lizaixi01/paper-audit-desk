import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10758s3

def claim_1 : Prop :=
  ∀ {α : Type} (V1 : Finset α) (Delta : ℕ)
    (degree : α → ℕ) (neighbors2 : α → Finset α),
    2 ≤ Delta →
    (∀ v ∈ V1,
      1 ≤ degree v ∧ degree v ≤ Delta ∧ (neighbors2 v).card + 1 = degree v) →
    ∀ v ∈ V1,
      (1 : ℝ) / ((Delta : ℝ) * (degree v : ℝ)) =
        Finset.sum (neighbors2 v) (fun _ =>
          (1 : ℝ) / ((Delta : ℝ) * (degree v : ℝ) * ((degree v : ℝ) - 1)))

end Audit.A10758s3
