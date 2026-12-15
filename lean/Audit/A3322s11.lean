import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3322s11

noncomputable def edgeDistinguishes {α : Type*} (G : SimpleGraph α) (w : α) (e₁ e₂ : Sym2 α) : Prop :=
  ∀ a b c d : α, e₁ = Sym2.mk a b → e₂ = Sym2.mk c d →
    min (G.edist a w) (G.edist b w) ≠ min (G.edist c w) (G.edist d w)

def isEdgeMetricGenerator {α : Type*} (G : SimpleGraph α) (S : Set α) : Prop :=
  ∀ e₁ e₂ : Sym2 α, e₁ ∈ G.edgeSet → e₂ ∈ G.edgeSet → e₁ ≠ e₂ →
    ∃ w ∈ S, edgeDistinguishes G w e₁ e₂

def isMetricGenerator {α : Type*} (G : SimpleGraph α) (S : Set α) : Prop :=
  ∀ x y : α, x ≠ y → ∃ w ∈ S, G.edist w x ≠ G.edist w y

noncomputable def edgeMetricDimension {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset α, S.card = k ∧ isEdgeMetricGenerator G (S : Set α)}

noncomputable def metricDimension {α : Type*} (G : SimpleGraph α) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset α, S.card = k ∧ isMetricGenerator G (S : Set α)}

def claim_1 : Prop :=
  ∀ q : ℤ, 1 ≤ q → ∃ (α : Type) (G : SimpleGraph α),
    Nonempty α ∧ G.Preconnected ∧ (edgeMetricDimension G : ℤ) - (metricDimension G : ℤ) ≥ q

end Audit.A3322s11
