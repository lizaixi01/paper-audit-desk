import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s22

def DiscretelyGeodesic (X : Type*) [MetricSpace X] : Prop :=
  (∀ x y : X, ∃ n : ℤ, dist x y = (n : ℝ)) ∧
  (∀ x y : X, ∃ γ : Fin (⌊dist x y⌋₊ + 1) → X,
    Function.Injective γ ∧
    γ ⟨0, Nat.zero_lt_succ _⟩ = x ∧
    γ ⟨⌊dist x y⌋₊, Nat.lt_succ_self _⟩ = y ∧
    ∀ i j : Fin (⌊dist x y⌋₊ + 1), i ≤ j →
      dist (γ i) (γ j) = (dist x y) * ((j : ℝ) - (i : ℝ)) /
        (((⌊dist x y⌋₊ + 1 : ℕ) - 1 : ℕ) : ℝ))

def interval {X : Type*} [MetricSpace X] (x y : X) : Set X :=
  {v | dist x v + dist v y = dist x y}

def cone {X : Type*} [MetricSpace X] (x v : X) : Set X :=
  {y | v ∈ interval x y}

def StableIntervals {X : Type*} [MetricSpace X] (β : ℝ) : Prop :=
  0 ≤ β ∧
  ∀ (x y y' : X), dist y y' = 1 →
    Metric.hausdorffDist (interval x y) (interval x y') ≤ β

def claim_1 : Prop :=
  ∀ (X : Type*) [MetricSpace X] (β : ℝ),
    DiscretelyGeodesic X → StableIntervals (X := X) β →
    ∀ (x x' v : X),
      (∀ u : X, dist x u - dist x v ≤ dist x' u - dist x' v) →
      cone x v ⊆ cone x' v ∧
      ((∀ u : X, dist x u - dist x v = dist x' u - dist x' v) →
        cone x v = cone x' v)

end Audit.A2824s22
