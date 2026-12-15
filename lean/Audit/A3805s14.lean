import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3805s14

noncomputable def nbrs {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => G.Adj v u)

noncomputable def deg {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ :=
  (nbrs G v).card

noncomputable def indepPoly {V : Type} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ := by
  classical
  exact ∑ I ∈ Finset.univ.powerset.filter
    (fun s : Finset V => ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v), lam ^ I.card

noncomputable def Vk {V : Type} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => G.dist w v = k)

noncomputable def Vge {V : Type} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => k ≤ G.dist w v)

noncomputable def remNbrs {V : Type} [Fintype V] (G : SimpleGraph V) (w u : V) : ℕ := by
  classical
  exact (nbrs G u).filter (fun v => v ≠ w ∧ ¬ G.Adj w v) |>.card

noncomputable def delWN {V : Type} (G : SimpleGraph V) (w : V) :
    SimpleGraph {x : V // x ≠ w ∧ ¬ G.Adj w x} :=
  G.induce {x | x ≠ w ∧ ¬ G.Adj w x}

noncomputable def claim_1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (w : V) (lam : ℝ),
    G.Connected → 0 < lam → (∀ v : V, deg G v ≤ deg G w) →
    lam * indepPoly (delWN G w) lam =
      lam *
        (∏ v ∈ Vk G w 2,
          (((remNbrs G w v : ℝ) + 1) * lam + 1) ^
            (1 / ((remNbrs G w v : ℝ) + 1))) *
        (∏ v ∈ Vge G w 3,
          (((deg G v : ℝ) + 1) * lam + 1) ^
            (1 / ((deg G v : ℝ) + 1)))

end Audit.A3805s14
