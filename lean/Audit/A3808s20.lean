import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s20

noncomputable def lapMat (n : Nat) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i = j then ∑ k : Fin n, if G.Adj i k then w i k else 0
    else if G.Adj i j then -w i j else 0

noncomputable def effRes {n : Nat} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (w : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  let M : Matrix (Fin n) (Fin n) ℝ :=
    lapMat n G w + Matrix.of fun _ _ => (1 : ℝ) / (n : ℝ)
  let d : Fin n → ℝ := fun i => if i = v then 1 else if i = u then -1 else 0
  ∑ i, ∑ j, d i * (M⁻¹ i j * d j)

noncomputable def spanningTrees {n : Nat} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Finset (Finset (Sym2 (Fin n))) := by
  classical
  exact G.edgeFinset.powerset.filter fun T =>
    (SimpleGraph.fromEdgeSet (↑T : Set (Sym2 (Fin n)))).IsTree

noncomputable def spanningTreeProb {n : Nat} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Sym2 (Fin n)) : ℝ :=
  (((spanningTrees G).filter fun T => e ∈ T).card : ℝ) /
    ((spanningTrees G).card : ℝ)

def claim_1 : Prop :=
  ∀ (n : Nat) [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    ∀ (w : Fin n → Fin n → ℝ),
      (∀ u v : Fin n, G.Adj u v → 0 < w u v) →
      (∀ u v : Fin n, w u v = w v u) →
      ∀ u v : Fin n, G.Adj u v →
        effRes G w u v = spanningTreeProb G s(u, v)

end Audit.A3808s20
