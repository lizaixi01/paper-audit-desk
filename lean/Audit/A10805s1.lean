import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10805s1

def alignmentFeasible {K : ℕ} (M N d : Fin K → ℕ)
    (H : (i j : Fin K) → Matrix (Fin (N i)) (Fin (M j)) ℂ) : Prop :=
  ∃ V : (i : Fin K) → Matrix (Fin (M i)) (Fin (d i)) ℂ,
    ∃ U : (i : Fin K) → Matrix (Fin (N i)) (Fin (d i)) ℂ,
      (∀ i, (V i).conjTranspose * V i = 1) ∧
      (∀ i, (U i).conjTranspose * U i = 1) ∧
      (∀ i j, j ≠ i → (U i).conjTranspose * H i j * V j = 0) ∧
      (∀ i, Matrix.rank ((U i).conjTranspose * H i i * V i) = d i)

def claim_1 : Prop :=
  ∀ {K : ℕ} (M N d : Fin K → ℕ)
    (H : (i j : Fin K) → Matrix (Fin (N i)) (Fin (M j)) ℂ),
    (∀ i, d i ≤ min (M i) (N i)) →
      alignmentFeasible M N d H ↔
        alignmentFeasible N M d (fun i j => (H j i).conjTranspose)

end Audit.A10805s1
