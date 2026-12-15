import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s51

def claim_1 : Prop :=
  ∀ (α : Type) (Delta : ℕ) (d : α → ℕ) (V1 : Finset α) (E2 : Finset (α × α)) (T : α → Finset α),
    2 ≤ Delta →
    (∀ v u, u ∈ T v ↔ (u, v) ∈ E2) →
    (∀ v ∈ V1, ((T v).card : ℝ) = (d v : ℝ) - 1) →
    ∀ v ∈ V1,
      1 / ((Delta : ℝ) * (d v : ℝ)) =
        ∑ u ∈ T v, 1 / ((Delta : ℝ) * (d v : ℝ) * ((d v : ℝ) - 1))

end Audit.A3761s51
