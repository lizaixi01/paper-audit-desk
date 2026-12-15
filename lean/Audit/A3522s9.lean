import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s9

noncomputable def eigs (W : Type) [Finite W] [DecidableEq W] (H : SimpleGraph W) : W → ℝ := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  have h : (H.adjMatrix ℝ).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]
  exact h.eigenvalues
noncomputable def lambda1 (W : Type) [Finite W] [DecidableEq W] (H : SimpleGraph W) : ℝ :=
  ⨆ i, eigs W H i
def ballSet (V : Type) (G : SimpleGraph V) (r : ℕ) (v : V) : Set V :=
  {w | ∃ p : G.Walk v w, p.length ≤ r}
def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ), 0 < r →
    (∑ i : V, (eigs V G i) ^ (2 * r)) ≤
      ∑ v : V, (lambda1 (ballSet V G r v) (G.induce (ballSet V G r v))) ^ (2 * r)

end Audit.A3522s9
