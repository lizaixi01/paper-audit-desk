import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s27

universe u

def PropertyA (X : Type u) [MetricSpace X] : Prop :=
  ∃ f : X → (ℕ → ℝ),
    (∀ x, BddAbove (Set.range (fun n => |f x n|))) ∧
    ∃ ρ δ : ℝ → ℝ,
      Monotone ρ ∧ Monotone δ ∧
      (∀ x y, ⨆ n, |f x n - f y n| ≤ ρ (dist x y)) ∧
      (∀ x y, δ (dist x y) ≤ ⨆ n, |f x n - f y n|)

def BoundedGeometry (X : Type u) [MetricSpace X] : Prop :=
  ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ x : X,
    (Metric.ball x r).ncard ≤ N

def IsCover {X : Type u} [MetricSpace X] (U : Set (Set X)) : Prop :=
  ⋃₀ U = Set.univ

def BoundedFamily {X : Type u} [MetricSpace X] (U : Set (Set X)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ V ∈ U, Metric.diam V ≤ C

def Exact (X : Type u) [MetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε →
    ∃ U : Set (Set X),
      IsCover U ∧ BoundedFamily U ∧
      ∃ ψ : {V : Set X // V ∈ U} → X → ℝ,
        (∀ V x, ψ V x ≠ 0 → x ∈ (V : Set X)) ∧
        (∀ V x, 0 ≤ ψ V x) ∧
        (∀ x, ∑' V : {V : Set X // V ∈ U}, ψ V x = 1) ∧
        (∀ x y, dist x y ≤ R →
          (∑' V : {V : Set X // V ∈ U}, |ψ V x - ψ V y|) ≤ ε)

def claim_1 : Prop :=
  ∀ (X : Type u) [MetricSpace X],
    PropertyA X → Exact X ∧
      (BoundedGeometry X → Exact X → PropertyA X)

end Audit.A3637s27
