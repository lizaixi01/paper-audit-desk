import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8976

noncomputable def graphSpectrum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Multiset ℝ := by
  classical
  exact Finset.univ.val.map (Matrix.IsHermitian.eigenvalues
    (Matrix.isHermitian_iff_isSymm.mpr (SimpleGraph.isSymm_adjMatrix (α := ℝ) (G := G))))

noncomputable def spectralExceptions {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Multiset ℝ :=
  (graphSpectrum G).filter (fun x => x ≠ 1 ∧ x ≠ -1)

def HasTwoExceptions {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ r s : ℝ, r > 1 ∧ s < -1 ∧ spectralExceptions G = r ::ₘ s ::ₘ 0

def InG {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  G.Connected ∧ HasTwoExceptions G

noncomputable def outgoingEdgeCount {V : Type} [Fintype V] (G : SimpleGraph V) (C : Finset V) : ℕ := by
  classical
  exact ∑ v : V, if v ∉ C then (G.neighborSet v ∩ (C : Set V)).ncard else 0

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (C : Finset V),
    InG G → ¬ G.IsBipartite → G.IsMaximumClique C →
      (∀ C' : Finset V, G.IsMaximumClique C' → outgoingEdgeCount G C ≤ outgoingEdgeCount G C') →
        ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧ X ∪ Y = C ∧ Disjoint X Y ∧
          ∀ v : V, v ∉ C →
            (G.neighborSet v ∩ (C : Set V) = (X : Set V)) ∨
            (G.neighborSet v ∩ (C : Set V) = (Y : Set V)) ∨
            (G.neighborSet v ∩ (C : Set V) = ∅)

end Audit.A8976
