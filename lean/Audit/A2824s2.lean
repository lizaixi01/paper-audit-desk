import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s2

def IsHyperbolic (X : Type) [MetricSpace X] (δ : ℝ) : Prop :=
  ∀ w x y z : X,
    dist w x + dist y z ≤
      max (dist w y + dist x z) (dist x y + dist w z) + δ

def IsGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X,
    ∃ γ : ℝ → X,
      γ 0 = x ∧
      γ 1 = y ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          dist (γ s) (γ t) = |t - s| * dist x y

def IsDiscreteGeodesic (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X,
    ∃ l : ℕ,
      dist x y = l ∧
      ∃ γ : ℕ → X,
        γ 0 = x ∧
        γ l = y ∧
        ∀ i : ℕ, i ≤ l →
          ∀ j : ℕ, j ≤ l →
            dist (γ i) (γ j) = |(i : ℝ) - (j : ℝ)|

def InjectiveMetricSpace (Y : Type) [MetricSpace Y] : Prop :=
  ∀ (B : Type) [MetricSpace B] (A : Set B) (f : A → Y),
    (∀ x y : A, dist (f x) (f y) ≤ dist x y) →
    ∃ F : B → Y,
      (∀ a : A, F a = f a) ∧
      ∀ x y : B, dist (F x) (F y) ≤ dist x y

structure IsometryEmbedding (X Y : Type) [MetricSpace X] [MetricSpace Y] where
  toFun : X → Y
  inj : Function.Injective toFun
  dist_eq : ∀ x y : X, dist (toFun x) (toFun y) = dist x y

structure InjectiveHull (X : Type) [MetricSpace X] where
  carrier : Type
  metric : MetricSpace carrier
  embedding : @IsometryEmbedding X carrier _ metric
  injectiveHullProperty : @InjectiveMetricSpace carrier metric

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (δ : ℝ),
    0 ≤ δ →
    IsHyperbolic X δ →
    ∀ H : InjectiveHull X,
      letI := H.metric
      IsHyperbolic H.carrier δ ∧
      (IsGeodesic X →
        ∀ y : H.carrier, ∃ x : X,
          dist y (H.embedding.toFun x) ≤ δ) ∧
      (IsDiscreteGeodesic X →
        ∀ y : H.carrier, ∃ x : X,
          dist y (H.embedding.toFun x) ≤ δ + 1 / 2)

end Audit.A2824s2
