import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s27

noncomputable def degOf {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact Fintype.card {u // G.Adj v u}

noncomputable def iNum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun I : Finset V => ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v)).card

noncomputable def edgeFactor {V : Type} [Fintype V] (G : SimpleGraph V) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v => ((2 : ℝ) ^ (degOf G u) + (2 : ℝ) ^ (degOf G v) - 1) ^ ((1 : ℝ) / ((degOf G u : ℝ) * (degOf G v : ℝ))), fun a b => by simp [add_comm, mul_comm]⟩

noncomputable def edgeProd {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact ∏ e ∈ G.edgeFinset, edgeFactor G e

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    (∀ v : V, degOf G v ≠ 0) →
    (∀ v : V, degOf G v ≤ 5) →
    (iNum G : ℝ) ≤ edgeProd G

end Audit.A3613s27
