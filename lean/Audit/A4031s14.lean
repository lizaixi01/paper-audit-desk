import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4031s14

open scoped BigOperators

noncomputable def deg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u : V => G.Adj v u)).card

noncomputable def remVerts {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V => v ≠ w ∧ ¬ G.Adj w v)

noncomputable def layer {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V => G.dist w v = k)

noncomputable def layerGe {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V => k ≤ G.dist w v)

noncomputable def indPolyOn {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Finset V) (lam : ℝ) : ℝ := by
  classical
  exact Finset.sum (S.powerset.filter (fun I : Finset V => G.IsIndepSet (I : Set V))) (fun I => lam ^ I.card)

noncomputable def fOf {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (v : V) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun u : V => u ≠ w ∧ ¬ G.Adj w u)).filter (fun u : V => G.Adj v u)).card

noncomputable def rpowTerm (a : ℕ) (lam : ℝ) : ℝ :=
  Real.rpow (((a : ℝ) + 1) * lam + 1) (1 / ((a : ℝ) + 1))

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) (Delta : ℕ) (w : V),
    G.Connected → 0 < lam →
    (∀ v : V, deg G v ≤ Delta) → deg G w = Delta →
    lam * indPolyOn G (remVerts G w) lam =
      lam * (Finset.prod (layer G w 2) (fun v => rpowTerm (fOf G w v) lam)) *
        (Finset.prod (layerGe G w 3) (fun v => rpowTerm (deg G v) lam))

end Audit.A4031s14
