import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4031s15

open scoped BigOperators

noncomputable def deg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun u : V => G.Adj v u)).card

noncomputable def layer {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v : V => G.dist w v = k)

noncomputable def fOf {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V) (v : V) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun u : V => u ≠ w ∧ ¬ G.Adj w u)).filter (fun u : V => G.Adj v u)).card

noncomputable def term1 (d : ℕ) (lam : ℝ) : ℝ :=
  Real.rpow ((d : ℝ) * lam + 1) (1 / (d : ℝ))

noncomputable def term2 (f d : ℕ) (lam : ℝ) : ℝ :=
  Real.rpow (((f : ℝ) + 1) * lam + 1) (1 / ((f : ℝ) + 1)) /
    Real.rpow (((d : ℝ) + 1) * lam + 1) (1 / ((d : ℝ) + 1))

def claim_1 : Prop :=
  ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) (Delta : ℕ) (w : V),
    G.Connected → 0 < lam →
    (∀ v : V, deg G v ≤ Delta) → deg G w = Delta →
    (Finset.prod (layer G w 1) (fun v => term1 (deg G v) lam)) +
      lam * (Finset.prod (layer G w 2) (fun v => term2 (fOf G w v) (deg G v) lam)) ≥
      Real.rpow (((Delta : ℝ) + 1) * lam + 1) (1 / ((Delta : ℝ) + 1)) *
        (Finset.prod (layer G w 1) (fun v => term1 (deg G v) lam))

end Audit.A4031s15
