import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3450s1

def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Set (Fin n → ℝ)) (v : Fin n → ℝ),
    IsClosed K → Convex ℝ K → v ∉ K →
      ∃ (t : ℝ) (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ),
        t < φ v ∧ ∀ w ∈ K, φ w ≤ t

end Audit.A3450s1
