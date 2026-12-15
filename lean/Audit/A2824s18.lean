import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2824s18

def Interval {X : Type*} [MetricSpace X] (x y : X) : Set X :=
  {v : X | dist x v + dist v y = dist x y}

def Cone {X : Type*} [MetricSpace X] (x v : X) : Set X :=
  {y : X | v ∈ Interval x y}

def InA {X : Type*} [MetricSpace X] (f : X → ℝ) (x y : X) : Prop :=
  f x + f y = dist x y

def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (f : X → ℝ),
    (∀ x y : X, f x + f y ≥ dist x y) →
    ∀ x y x' y' : X,
      InA f x y →
      InA f x' y' →
      (dist x y + dist x' y' ≤ dist x y' + dist x' y →
        InA f x y' ∧ InA f x' y) ∧
      ((Cone x y ∩ Cone x' y').Nonempty →
        InA f x y' ∧ InA f x' y) ∧
      ((Interval x y' ∩ Interval x' y).Nonempty →
        InA f x y' ∧ InA f x' y) ∧
      ((∃ v : X, v ∈ Interval x y ∩ Interval x' y' ∧ Cone x v = Cone x' v) →
        InA f x y' ∧ InA f x' y)

end Audit.A2824s18
