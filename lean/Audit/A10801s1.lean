import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10801s1

def claim_1 : Prop :=
  ∀ (m n T : ℕ)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ)
    (U0 : Matrix (Fin m) (Fin T) ℝ)
    (X0 X1 : Matrix (Fin n) (Fin T) ℝ),
    X1 = A * X0 + B * U0 →
    Matrix.rank
        (fun i j => Sum.elim (fun r : Fin m => U0 r j)
          (fun r : Fin n => X0 r j) i) = Fintype.card (Fin m ⊕ Fin n) →
    (∀ Q : Matrix (Fin T) (Fin n) ℝ,
      (Matrix.fromBlocks (X0 * Q) (X1 * Q) (Matrix.transpose (X1 * Q)) (X0 * Q)).PosDef →
      Filter.Tendsto
        (fun k : ℕ => (A + B * (U0 * Q * (X0 * Q)⁻¹)) ^ k) Filter.atTop
        (nhds (0 : Matrix (Fin n) (Fin n) ℝ))) ∧
    (∀ K : Matrix (Fin m) (Fin n) ℝ,
      Filter.Tendsto (fun k : ℕ => (A + B * K) ^ k) Filter.atTop
        (nhds (0 : Matrix (Fin n) (Fin n) ℝ)) →
      ∃ Q : Matrix (Fin T) (Fin n) ℝ,
        (Matrix.fromBlocks (X0 * Q) (X1 * Q) (Matrix.transpose (X1 * Q)) (X0 * Q)).PosDef ∧
        K = U0 * Q * (X0 * Q)⁻¹)

end Audit.A10801s1
