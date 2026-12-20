import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8889s6

def claim_1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.IsBipartite →
      ∀ α : ℝ, (1 / 2 : ℝ) < α → α < 1 →
        let K : SimpleGraph (Fin ((Fintype.card V + 1) / 2) ⊕ Fin (Fintype.card V / 2)) :=
          completeBipartiteGraph _ _
        let A := fun {W : Type _} [Fintype W] [DecidableEq W] (H : SimpleGraph W) =>
          Matrix.diagonal (fun i => α * (H.degree i : ℝ)) + (1 - α) • H.adjMatrix ℝ
        let μ := fun {W : Type _} [Fintype W] [DecidableEq W] (B : Matrix W W ℝ) =>
          sInf { r : ℝ | ∃ x : W → ℝ, x ≠ 0 ∧ B.mulVec x = r • x }
        μ (A K) ≤ μ (A G) ∧
          (μ (A G) = μ (A K) ↔ Nonempty (G ≃g K))

end Audit.A8889s6
