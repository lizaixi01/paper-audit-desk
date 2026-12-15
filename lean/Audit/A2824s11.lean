import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s11

def Delta (X : Type) [MetricSpace X] :=
  {f : X → ℝ // ∀ x y : X, dist x y ≤ f x + f y}

def Hull (X : Type) [MetricSpace X] :=
  {f : X → ℝ // (∀ x y : X, dist x y ≤ f x + f y) ∧
    ∀ g : X → ℝ, (∀ x y : X, dist x y ≤ g x + g y) →
      (∀ x : X, g x ≤ f x) → g = f}

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [Nonempty X],
    ∃ (B : (X ≃ᵢ X) → Hull X → Hull X) (p : Delta X → Hull X),
      (∀ f : Delta X, ∀ x : X, (p f).1 x ≤ f.1 x) ∧
      (∀ f : Delta X, ∀ h : Hull X, ∀ d : Delta X,
        (∀ x : X, d.1 x = h.1 x) → p d = h) ∧
      (∀ f g : Delta X, ∀ C : ℝ,
        (∀ x : X, |f.1 x - g.1 x| ≤ C) →
        ∀ x : X, |(p f).1 x - (p g).1 x| ≤ C) ∧
      (∀ (L₁ L₂ : X ≃ᵢ X) (f : Hull X),
        B (L₁.trans L₂) f = B L₂ (B L₁ f)) ∧
      (∀ f : Hull X, B (IsometryEquiv.refl X) f = f) ∧
      ∀ L : X ≃ᵢ X,
        (∀ f : Hull X, ∀ x : X, (B L f).1 x = f.1 (L.symm x)) ∧
        Function.Bijective (B L) ∧
        (∀ f g : Hull X, ∀ C : ℝ,
          (∀ x : X, |f.1 x - g.1 x| ≤ C) ↔
          ∀ x : X, |(B L f).1 x - (B L g).1 x| ≤ C) ∧
        (∀ f : Hull X, ∀ y : X, (∀ x : X, f.1 x = dist x y) →
          ∀ x : X, (B L f).1 x = dist x (L y)) ∧
        (∀ B' : Hull X → Hull X, Function.Bijective B' →
          (∀ f g : Hull X, ∀ C : ℝ,
            (∀ x : X, |f.1 x - g.1 x| ≤ C) ↔
            ∀ x : X, |(B' f).1 x - (B' g).1 x| ≤ C) →
          (∀ f : Hull X, ∀ y : X, (∀ x : X, f.1 x = dist x y) →
            ∀ x : X, (B' f).1 x = dist x (L y)) →
          B' = B L) ∧
        (∀ f : X → ℝ, (∀ x y : X, dist x y ≤ f x + f y) →
          ∀ x y : X, dist x y ≤ f (L.symm x) + f (L.symm y)) ∧
        (∀ f : X → ℝ, (∀ x y : X, dist x y ≤ f x + f y) →
          ∃ g : X → ℝ, (∀ x y : X, dist x y ≤ g x + g y) ∧
            ∀ x : X, g (L.symm x) = f x) ∧
        ∀ f g : Delta X, (∀ x : X, g.1 x = f.1 (L.symm x)) →
          B L (p f) = p g

end Audit.A2824s11
