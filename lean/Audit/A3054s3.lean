import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3054s3

def EHProperty {V : Type} (H : SimpleGraph V) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W),
      (∀ f : V → W, Function.Injective f →
        ¬ (∀ x y, G.Adj (f x) (f y) ↔ H.Adj x y)) →
      (∃ s : Finset W,
        (Fintype.card W : ℝ) ^ δ ≤ (s.card : ℝ) ∧
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y)) ∨
      (∃ s : Finset W,
        (Fintype.card W : ℝ) ^ δ ≤ (s.card : ℝ) ∧
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬ G.Adj x y))

def SubstituteAdj {V₁ V₂ : Type}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v : V₁)
    (x y : {x : V₁ // x ≠ v} ⊕ V₂) : Prop :=
  match x, y with
  | .inl x, .inl y => H₁.Adj x.val y.val
  | .inr x, .inr y => H₂.Adj x y
  | .inl x, .inr y => H₁.Adj x.val v
  | .inr x, .inl y => H₁.Adj y.val v

def ObtainedBySubstitution {V₁ V₂ W : Type}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (v : V₁)
    (H : SimpleGraph W) : Prop :=
  ∃ f : W ≃ ({x : V₁ // x ≠ v} ⊕ V₂),
    ∀ x y, H.Adj x y ↔ SubstituteAdj H₁ H₂ v (f x) (f y)

def claim_1 : Prop :=
  ∀ (V₁ V₂ W : Type) [Fintype V₁] [Fintype V₂] [Fintype W]
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂),
    2 ≤ Fintype.card V₁ →
    2 ≤ Fintype.card V₂ →
    EHProperty H₁ → EHProperty H₂ →
      ∀ (v : V₁) (H : SimpleGraph W),
        ObtainedBySubstitution H₁ H₂ v H → EHProperty H

end Audit.A3054s3
