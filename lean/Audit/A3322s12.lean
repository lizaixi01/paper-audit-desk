import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s12

noncomputable def edgeDistToVertex {V : Type*} (G : SimpleGraph V) (e : Sym2 V) (w : V) : ℕ∞ :=
  min (G.edist e.out.1 w) (G.edist e.out.2 w)

def IsEdgeMetricGenerator {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ e₁ e₂ : Sym2 V, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDistToVertex G e₁ w ≠ edgeDistToVertex G e₂ w

def claim_1 : Prop :=
  ∀ {V : Type*} [DecidableEq V] (G : SimpleGraph V), G.Connected →
    ∀ (S : Finset V), IsEdgeMetricGenerator G S →
    ∀ (n : ℕ) (a1 a2 b1 b2 T F : Fin n → V) (i : Fin n),
      G.Adj (T i) (a1 i) → G.Adj (T i) (a2 i) →
      G.Adj (b1 i) (a1 i) → G.Adj (b2 i) (a2 i) →
      G.Adj (F i) (b1 i) → G.Adj (F i) (b2 i) →
      a1 i ∈ S ∨ a2 i ∈ S ∨ b1 i ∈ S ∨ b2 i ∈ S

end Audit.A3322s12
