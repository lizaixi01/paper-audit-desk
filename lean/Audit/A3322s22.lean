import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s22

noncomputable def edgeDist {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (v : V) : ℕ :=
  min (G.dist e.out.1 v) (G.dist e.out.2 v)

def isEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    ∃ s ∈ S, edgeDist G e₁.1 s ≠ edgeDist G e₂.1 s

noncomputable def edimG {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, S.card = n ∧ isEdgeMetricGenerator G S}

noncomputable def diamG {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {d : ℕ | ∃ u v : V, G.dist u v = d}

def claim_1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    ∀ k D : ℕ, edimG G = k → diamG G = D →
      Nat.card G.edgeSet ≤ (D + 1) ^ k

end Audit.A3322s22
