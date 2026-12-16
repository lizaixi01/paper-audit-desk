import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3835s37

noncomputable def dgr {V : Type*} (G : SimpleGraph V) (v : V) : ℕ :=
  Set.ncard {w : V | G.Adj v w}

noncomputable def maxdeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup (dgr G)

noncomputable def msize {V : Type*} (G : SimpleGraph V) : ℕ :=
  Set.ncard {e : Sym2 V | e ∈ G.edgeSet}

noncomputable def muG {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ :=
  haveI : DecidableRel G.Adj := fun u v => Classical.propDecidable _
  sSup {x : ℝ | ((G.adjMatrix ℝ).charpoly).eval x = 0}

def irregular {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ u v : V, dgr G u ≠ dgr G v

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 4 ≤ n →
    irregular G →
      muG G - 2 * (msize G : ℝ) / (n : ℝ) >
        1 / ((n : ℝ) * (maxdeg G : ℝ) + 2 * (n : ℝ))

end Audit.A3835s37
