import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s35

open Classical

noncomputable def adjHerm (n : ℕ) (G : SimpleGraph (Fin n)) : (G.adjMatrix ℝ).IsHermitian := by
  show (G.adjMatrix ℝ).conjTranspose = G.adjMatrix ℝ
  ext i j
  simp only [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, star_trivial]
  by_cases h : G.Adj i j
  · have hj : G.Adj j i := (G.adj_comm i j).mp h
    rw [if_pos hj, if_pos h]
  · have hj : ¬ G.Adj j i := fun hj => h ((G.adj_comm j i).mp hj)
    rw [if_neg hj, if_neg h]

noncomputable def muVal (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (Set.range (adjHerm n G).eigenvalues)

noncomputable def DeltaVal (n : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup (fun v => G.degree v)

noncomputable def quotientMatrix (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, ((k : ℝ) - 1) / ((n : ℝ) - 1);
     (k : ℝ) - 1, (k : ℝ) - (((k : ℝ) - 1) / ((n : ℝ) - 1))]

noncomputable def quotientCharacteristic (n k : ℕ) (x : ℝ) : ℝ :=
  (quotientMatrix n k).charpoly.eval x

noncomputable def cVal (n k : ℕ) : ℝ :=
  ((n : ℝ) * (k : ℝ) - 1) / (n : ℝ) + 1 / ((n : ℝ) * ((k : ℝ) + 3))

def claim_1 : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (u : Fin n),
    4 ≤ n →
    k ≤ n - 2 →
    2 ≤ k →
    1 ≤ G.degree u →
    G.degree u = k - 1 →
    (∀ v : Fin n, v ≠ u → G.degree v = k) →
    DeltaVal n G = k →
    2 * G.edgeFinset.card = n * k - 1 →
    quotientCharacteristic n k (muVal n G) ≥ 0 ∧
      quotientCharacteristic n k (cVal n k) < 0

end Audit.A3835s35
