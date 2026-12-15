import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s17

noncomputable def edgeDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (e : G.edgeSet) (v : V) : ℕ := by
  classical
  exact sInf {d : ℕ | ∃ w ∈ (e : Sym2 V), G.dist w v = d}

noncomputable def EdgeMetricGenerator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) : Prop := by
  classical
  exact ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDist G e₁ w ≠ edgeDist G e₂ w

noncomputable def edim {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ S : Finset V, S.card = k ∧ EdgeMetricGenerator G S}

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (n : ℕ),
    G.Connected → Fintype.card V = n → edim G = n - 1 →
      ∀ u v : V, u ≠ v → (G.neighborSet u ∩ G.neighborSet v).Nonempty

end Audit.A3322s17
