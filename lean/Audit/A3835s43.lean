import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s43

open Classical in
noncomputable def adjacencyMatrixReal (n : ℕ) (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then 1 else 0

noncomputable def realEigenvalues (n : ℕ) (G : SimpleGraph (Fin n)) : Set ℝ :=
  {μ | ∃ x : Fin n → ℝ, x ≠ 0 ∧ (adjacencyMatrixReal n G).mulVec x = μ • x}

noncomputable def spectralRadius (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (realEigenvalues n G)

noncomputable def lambdaValue (n k l : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  (spectralRadius n G) ^ 2 - ((k : ℝ) + 1 - (l : ℝ)) * spectralRadius n G
    - ((n : ℝ) - 1) * (l : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (k l : ℕ) (G : SimpleGraph (Fin n)),
    k ≤ l →
    lambdaValue n k l G ≤ 0 →
    spectralRadius n G ≤
      ((k : ℝ) - (l : ℝ) + 1 +
        Real.sqrt (((k : ℝ) - (l : ℝ) + 1) ^ 2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2

end Audit.A3835s43
