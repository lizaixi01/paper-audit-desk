import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s36

noncomputable def muSpec {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let hAdj : (G.adjMatrix ℝ).IsHermitian := by
    rw [Matrix.IsHermitian]
    ext i j
    simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.adj_comm]
  sSup (Set.range hAdj.eigenvalues)

def IsSubregular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.maxDegree - G.minDegree = 1 ∧
    ∃ u : V, ∀ v w : V, v ≠ u → w ≠ u → G.degree v = G.degree w

def claim_1 : Prop :=
  ∀ (n m Δ : ℕ) (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
    4 ≤ n →
    Fintype.card V = n →
    G.edgeFinset.card = m →
    G.maxDegree = Δ →
    ((∃ x y : V, G.degree x ≠ G.degree y) ∧ ¬ IsSubregular G →
      muSpec G - 2 * (m : ℝ) / (n : ℝ) >
        1 / ((2 : ℝ) * (m : ℝ) + 2 * (n : ℝ))) ∧
    (IsSubregular G →
      muSpec G - 2 * (m : ℝ) / (n : ℝ) >
        1 / ((n : ℝ) * (Δ : ℝ) + 2 * (n : ℝ)))

end Audit.A3835s36
