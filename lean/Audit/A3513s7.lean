import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3513s7

open SimpleGraph

noncomputable def innerDegree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v u : V) : ℕ := by
  classical
  exact (G.neighborFinset u ∩ G.neighborFinset v).card

noncomputable def neighborDegreeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (i : ℕ) : ℕ := by
  classical
  exact ((G.neighborFinset v).filter (fun u => G.degree u = i)).card

noncomputable def distanceTwoSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z =>
    z ≠ v ∧ ¬ G.Adj v z ∧ ∃ u, G.Adj v u ∧ G.Adj u z)

noncomputable def crossingEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ := by
  classical
  exact (((G.neighborFinset v).product (distanceTwoSet G v)).filter
    (fun p => G.Adj p.1 p.2)).card

noncomputable def lowerDegreeTwoCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ := by
  classical
  exact ((distanceTwoSet G v).filter (fun z => G.degree z < 6)).card

noncomputable def lineGraphOfFourRegular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
    (H : SimpleGraph W) (_ : DecidableRel H.Adj)
    (hreg : ∀ w, H.degree w = 4),
    Nonempty (G ≃g H.lineGraph)

noncomputable def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    (∀ v, 3 ≤ G.degree v) →
    (∀ v, G.degree v ≤ 6) →
    (∀ v u, G.Adj v u → innerDegree G v u ≤ 2) →
    ¬ lineGraphOfFourRegular G →
    ∃ v, G.degree v = 6 ∧
      (1 ≤ neighborDegreeCount G v 3 ∨ neighborDegreeCount G v 6 ≤ 3 ∨
       (neighborDegreeCount G v 6 = 4 ∧ neighborDegreeCount G v 5 ≤ 1) ∨
       (neighborDegreeCount G v 6 = 4 ∧ neighborDegreeCount G v 5 = 2 ∧
         17 ≤ crossingEdges G v + (crossingEdges G v - (distanceTwoSet G v).card) +
           lowerDegreeTwoCount G v) ∨
       (neighborDegreeCount G v 6 = 5 ∧ neighborDegreeCount G v 4 = 1 ∧
         18 ≤ crossingEdges G v + (crossingEdges G v - (distanceTwoSet G v).card) +
           lowerDegreeTwoCount G v) ∨
       (neighborDegreeCount G v 6 = 5 ∧ neighborDegreeCount G v 5 = 1 ∧
         19 ≤ crossingEdges G v + (crossingEdges G v - (distanceTwoSet G v).card) +
           lowerDegreeTwoCount G v) ∨
       (neighborDegreeCount G v 6 = 6 ∧
         22 ≤ crossingEdges G v + (crossingEdges G v - (distanceTwoSet G v).card) +
           lowerDegreeTwoCount G v))

end Audit.A3513s7
