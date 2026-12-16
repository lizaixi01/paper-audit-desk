import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s9

noncomputable def graphEigenvalues {W : Type} [Fintype W] (H : SimpleGraph W) : W → ℝ := by
  classical
  have herm : (H.adjMatrix ℝ).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, star_trivial]
    by_cases h : H.Adj i j
    · rw [if_pos h, if_pos ((H.adj_comm i j).mp h)]
    · rw [if_neg h, if_neg (fun hb => h ((H.adj_comm i j).mpr hb))]
  exact herm.eigenvalues

noncomputable def graphSpecRad {W : Type} [Fintype W] (H : SimpleGraph W) : ℝ := by
  classical
  exact if h : Nonempty W then
    Finset.max' (Finset.univ.image (graphEigenvalues H))
      (Finset.image_nonempty.mpr (Finset.univ_nonempty_iff.mpr h))
    else 0

def rNbhdGraph {V : Type} (G : SimpleGraph V) (r : ℕ) (v : V) :
    SimpleGraph {u : V // G.edist v u ≤ (r : ℕ∞)} :=
  G.induce {u | G.edist v u ≤ (r : ℕ∞)}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r : ℕ), 0 < r →
    (∑ i : V, (graphEigenvalues G i) ^ (2 * r)) ≤
      ∑ v : V, (graphSpecRad (rNbhdGraph G r v)) ^ (2 * r)

end Audit.A3522s9
