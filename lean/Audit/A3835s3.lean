import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s3

noncomputable def adjMatrix (n : ℕ) (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => @ite ℝ (G.Adj i j) (Classical.propDecidable _) 1 0

noncomputable def adjHermitian (n : ℕ) (G : SimpleGraph (Fin n)) : (adjMatrix n G).IsHermitian := by
  ext i j
  by_cases h : G.Adj i j <;> by_cases h2 : G.Adj j i <;>
    simp_all [adjMatrix, Matrix.conjTranspose, SimpleGraph.adj_comm]

noncomputable def muGraph (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
  sSup (Set.range (adjHermitian n G).eigenvalues)

noncomputable def numCliques (n s : ℕ) (G : SimpleGraph (Fin n)) : ℕ :=
  (@Finset.filter (Finset (Fin n))
    (fun K => K.card = s ∧ G.IsClique (K : Set (Fin n)))
    (fun K => Classical.propDecidable _)
    Finset.univ).card

def claim_1 : Prop :=
  ∀ (n r : ℕ) (G : SimpleGraph (Fin n)),
  (∀ K : Finset (Fin n), K.card = r + 1 → ¬ G.IsClique (K : Set (Fin n))) →
  G ≠ SimpleGraph.turanGraph n r →
  (∀ s : ℕ, 2 ≤ s → s ≤ r →
    numCliques n s G < numCliques n s (SimpleGraph.turanGraph n r)) →
  muGraph n G ^ r ≤ ∑ s ∈ Finset.Icc 2 r, ((s - 1 : ℕ) : ℝ) *
    (numCliques n s G : ℝ) * muGraph n G ^ (r - s) →
  muGraph n G ^ r < ∑ s ∈ Finset.Icc 2 r, ((s - 1 : ℕ) : ℝ) *
    (numCliques n s (SimpleGraph.turanGraph n r) : ℝ) * muGraph n G ^ (r - s)

end Audit.A3835s3
