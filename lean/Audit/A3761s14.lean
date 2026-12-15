import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s14

noncomputable def indepPolyOn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ S.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v), lam ^ I.card

noncomputable def degG {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact G.degree v

noncomputable def distSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.edist w v = (k : ℕ∞))

noncomputable def distGeSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => (k : ℕ∞) ≤ G.edist w v ∧ G.edist w v ≠ ⊤)

noncomputable def remSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) : Finset V := by
  classical
  exact Finset.univ \ (insert w (G.neighborFinset w))

noncomputable def remDeg {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w v : V) : ℕ := by
  classical
  exact (G.neighborFinset v ∩ remSet G w).card

def claim_1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : V) (lam : ℝ),
    G.Connected →
    (∀ v : V, degG G v ≤ degG G w) →
    0 < lam →
    lam * indepPolyOn G (remSet G w) lam =
      lam *
        (∏ v ∈ distSet G w 2,
          (((remDeg G w v : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((remDeg G w v : ℝ) + 1))) *
        (∏ v ∈ distGeSet G w 3,
          (((degG G v : ℝ) + 1) * lam + 1) ^ ((1 : ℝ) / ((degG G v : ℝ) + 1)))

end Audit.A3761s14
