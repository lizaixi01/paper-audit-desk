import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s30

noncomputable def euclideanDistanceMatrix (n d : ℕ) (p : Fin n → Fin d → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    Real.sqrt
      ((Finset.univ : Finset (Fin d)).sum
        (fun k => (p i k - p j k) ^ 2))

def claim_1 : Prop :=
  (∀ (n : ℕ) (p : Fin n → Fin 2 → ℝ),
      Matrix.rank (euclideanDistanceMatrix n 2 p) = 2) ∧
    (∀ (n : ℕ) (p : Fin n → Fin 3 → ℝ),
      Matrix.rank (euclideanDistanceMatrix n 3 p) = 3)

end Audit.A10219s30
