import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2765s7

noncomputable def PaperAdjacency {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Matrix V V ℝ :=
  fun u v => by
    classical
    exact if G.Adj u v then 1 else 0

noncomputable def PaperSpectrum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Set ℝ :=
  {x | (PaperAdjacency G).charpoly.IsRoot x}

noncomputable def PaperMuN {n : ℕ}
    (G : SimpleGraph (Fin n)) : ℝ :=
  sInf (PaperSpectrum G)

noncomputable def PaperOmega {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sSup {s : ℕ | ∃ S : Finset V, S.card = s ∧ G.IsClique S}

noncomputable def PaperGraph (n m : ℕ) :=
  {G : SimpleGraph (Fin n) // by
    classical
    exact G.edgeSet.ncard = m}

noncomputable def claim_1 : Prop :=
  ∀ (n m : ℕ) (G : PaperGraph n m),
    let ω : ℕ := PaperOmega G.val
    PaperMuN G.val <
      -(2 / (ω : ℝ)) * ((2 * (m : ℝ) / (n : ℝ) ^ 2) ^ ω) * (n : ℝ)

end Audit.A2765s7
