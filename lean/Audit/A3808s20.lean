import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3808s20

universe u

noncomputable def wgraph.adjMat {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) : Matrix V V ℝ :=
  fun i j => if G.Adj i j then w (Sym2.mk i j) else 0

noncomputable def wgraph.laplacian {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i => ∑ j, wgraph.adjMat G w i j) - wgraph.adjMat G w

noncomputable def wgraph.pinv {V : Type u} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : Matrix V V ℝ :=
  if h : A.IsHermitian then
    (h.eigenvectorUnitary : Matrix V V ℝ) *
      Matrix.diagonal (fun i => if h.eigenvalues i = 0 then 0 else (h.eigenvalues i)⁻¹) *
      (h.eigenvectorUnitary : Matrix V V ℝ).conjTranspose
  else 0

noncomputable def wgraph.quadForm {V : Type u} [Fintype V]
    (M : Matrix V V ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, x i * M.mulVec x i

noncomputable def wgraph.effRes {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (u v : V) : ℝ :=
  wgraph.quadForm (wgraph.pinv (wgraph.laplacian G w))
    (Pi.single u 1 - Pi.single v 1)

noncomputable def wgraph.IsSpanningTree {V : Type u}
    (G T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.Connected ∧ T.IsAcyclic

open Classical in
noncomputable def wgraph.spanningTreeEdgeSets {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter
    (fun s => wgraph.IsSpanningTree G (SimpleGraph.fromEdgeSet (s : Set (Sym2 V))))

noncomputable def wgraph.treeWeight {V : Type u}
    (w : Sym2 V → ℝ) (s : Finset (Sym2 V)) : ℝ :=
  ∏ e ∈ s, w e

noncomputable def wgraph.spanningTreeProb {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ)
    (s : Finset (Sym2 V)) : ℝ :=
  if s ∈ wgraph.spanningTreeEdgeSets G then
    wgraph.treeWeight w s /
      ∑ t ∈ wgraph.spanningTreeEdgeSets G, wgraph.treeWeight w t
  else 0

noncomputable def wgraph.edgeInTreeProb {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  ∑ s ∈ wgraph.spanningTreeEdgeSets G,
    if e ∈ s then wgraph.spanningTreeProb G w s else 0

def claim_1 : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : Sym2 V → ℝ),
    G.Connected →
    (∀ e ∈ G.edgeSet, 0 < w e) →
    ∀ (u v : V), G.Adj u v →
      wgraph.effRes G w u v = wgraph.edgeInTreeProb G w (Sym2.mk u v)

end Audit.A3808s20
