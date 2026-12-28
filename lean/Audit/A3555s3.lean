import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s3

open scoped Classical

noncomputable def borosFurediTriangleCount
    (P : Finset (ℝ × ℝ)) (q : ℝ × ℝ) : ℕ :=
  ((P.powersetCard 3).filter
    (fun T => q ∈ convexHull ℝ (T : Set (ℝ × ℝ)))).card

def claim_1 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ P : Finset (ℝ × ℝ), P.card = n →
        ∃ q : ℝ × ℝ,
          (borosFurediTriangleCount P q : ℝ) ≥
            ((2 : ℝ) / 9 - ε) * (Nat.choose n 3 : ℝ)

end Audit.A3555s3
