import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3588s27

open scoped Classical

def boundedGeometry (X : Type) [MetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ x : X, ∀ S : Finset X,
    (∀ y ∈ S, dist x y ≤ R) → S.card ≤ N

def propertyA (X : Type) [MetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ S : ℝ, 0 < S ∧
    ∃ A : X → Finset (X × ℕ), (∀ x, (A x).Nonempty) ∧
      (∀ x y, dist x y ≤ R →
        (((A x \ A y) ∪ (A y \ A x)).card : ℝ) < ε*(A x ∩ A y).card) ∧
      ∀ x t, t ∈ A x → dist x t.1 ≤ S

def partition {X : Type} [MetricSpace X] (W : Set X) {I : Type}
    (cover : I → Set X) (R ε B : ℝ) : Prop :=
  (∀ i, cover i ⊆ W) ∧ (∀ x ∈ W, ∃ i, x ∈ cover i) ∧
  (∀ i, ∀ x ∈ cover i, ∀ y ∈ cover i, dist x y ≤ B) ∧
  ∃ φ : I → W → ℝ,
    (∀ i x, 0 ≤ φ i x ∧ φ i x ≤ 1 ∧ (x.val ∉ cover i → φ i x = 0)) ∧
    (∀ x : W, HasSum (fun i => φ i x) 1) ∧
    ∀ x y : W, dist x.val y.val ≤ R →
      ∃ v : ℝ, v ≤ ε ∧ HasSum (fun i => |φ i x - φ i y|) v

def exactSpace (X : Type) [MetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
    ∃ U : Set (Set X), U.Countable ∧ partition Set.univ (fun u : U => u.val) R ε B

set_option maxHeartbeats 100000 in
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (X : Type) [MetricSpace X],
    (boundedGeometry X → exactSpace X → propertyA X) ∧ (propertyA X → exactSpace X)

end Audit.A3588s27
