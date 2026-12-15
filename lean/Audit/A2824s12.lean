import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s12

universe u

def Injective (X : Type u) [MetricSpace X] : Prop :=
  ∀ (B : Type u) [MetricSpace B] (A : Set B) (f : A → X),
    (∀ a a' : A, dist (f a) (f a') ≤ dist (a : B) (a' : B)) →
    ∃ F : B → X,
      (∀ b b' : B, dist (F b) (F b') ≤ dist b b') ∧
      ∀ a : A, F (a : B) = f a

def GeodesicBicombing {X : Type u} [MetricSpace X]
    (γ : X → X → ℝ → X) : Prop :=
  (∀ x y : X, γ x y 0 = x) ∧
  (∀ x y : X, γ x y 1 = y) ∧
  (∀ x y : X, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
    dist (γ x y s) (γ x y t) = (t - s) * dist x y)

def claim_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X], Injective X →
    ∃ γ : X → X → ℝ → X,
      GeodesicBicombing γ ∧
      (∀ (x y x' y' : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        dist (γ x y t) (γ x' y' t) ≤
          (1 - t) * dist x x' + t * dist y y') ∧
      (∀ (x y : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
        γ x y t = γ y x (1 - t)) ∧
      (∀ (L : X → X),
        Function.Bijective L →
        (∀ x x' : X, dist (L x) (L x') = dist x x') →
        (∀ (x y : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
          L (γ x y t) = γ (L x) (L y) t))

end Audit.A2824s12
