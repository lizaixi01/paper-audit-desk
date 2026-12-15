import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s41

def claim_1 : Prop :=
  ∀ (n : ℕ) (k l : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (μ : ℝ) (x : Fin n → ℝ),
    k ≤ l →
    x ≠ 0 →
    (G.adjMatrix ℝ).mulVec x = μ • x →
    let A : Matrix (Fin n) (Fin n) ℝ := G.adjMatrix ℝ
    let C : Matrix (Fin n) (Fin n) ℝ :=
      A ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) • A -
        (((n : ℝ) - 1) * (l : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)
    C.mulVec x =
      (μ ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) * μ - ((n : ℝ) - 1) * (l : ℝ)) • x

end Audit.A3835s41
