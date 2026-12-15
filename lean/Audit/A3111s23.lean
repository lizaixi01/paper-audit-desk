import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3111s23

open scoped BigOperators

def PaperBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V → Bool, ∀ u v, G.Adj u v → c u ≠ c v

noncomputable def PaperSignlessLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun i j => (if i = j then (G.degree i : ℝ) else 0) +
    (if G.Adj i j then 1 else 0)

def PaperOddCycleEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (E : Finset (Sym2 V)) : Prop := by
  classical
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  exact H ≤ G ∧ 3 ≤ E.card ∧ E.card % 2 = 1 ∧
    (∀ v : V, v ∈ H.support → H.degree v = 2) ∧
    ∀ u v : V, u ∈ H.support → v ∈ H.support → H.Reachable u v

noncomputable def PaperOddCycleFinsets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter (PaperOddCycleEdges G)

noncomputable def oc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  (PaperOddCycleFinsets G).card

def PaperOddUnicyclic {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop := by
  classical
  exact G.Connected ∧ G.edgeFinset.card = Fintype.card V ∧
    ∃ E : Finset (Sym2 V), PaperOddCycleEdges G E

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (PaperSignlessLaplacian G).det / 4 ≥ (oc G : ℝ) ∧
    ((PaperSignlessLaplacian G).det / 4 = (oc G : ℝ) ↔
      PaperBipartite G ∨ PaperOddUnicyclic G)

end Audit.A3111s23
