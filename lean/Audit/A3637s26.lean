import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s26

def ExactFamily (ι : Type) [Countable ι] (X : ι → Type)
    [∀ i, MetricSpace (X i)] : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ∃ κ : Type,
    ∃ U : κ → Set (X i), ∃ φ : κ → X i → ℝ,
    (∀ x, ∃ k, x ∈ U k) ∧
    (∀ k x, 0 ≤ φ k x ∧ φ k x ≤ 1) ∧
    (∀ k x, x ∉ U k → φ k x = 0) ∧
    (∀ x, tsum (fun k => φ k x) = 1) ∧
    (∀ k x y, x ∈ U k → y ∈ U k → dist x y ≤ B) ∧
    (∀ x y, dist x y ≤ R →
      tsum (fun k => |φ k x - φ k y|) ≤ ε)

def EquiExactFamily (ι : Type) [Countable ι] (X : ι → Type)
    [∀ i, MetricSpace (X i)] : Prop :=
  ∀ R ε : ℝ, 0 < R → 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∃ Λ : Type, ∀ i,
    ∃ U : Λ → Set (X i), ∃ φ : Λ → X i → ℝ,
    (∀ x, ∃ k, x ∈ U k) ∧
    (∀ k x, 0 ≤ φ k x ∧ φ k x ≤ 1) ∧
    (∀ k x, x ∉ U k → φ k x = 0) ∧
    (∀ x, tsum (fun k => φ k x) = 1) ∧
    (∀ k x y, x ∈ U k → y ∈ U k → dist x y ≤ B) ∧
    (∀ x y, dist x y ≤ R →
      tsum (fun k => |φ k x - φ k y|) ≤ ε)

def claim_1 : Prop :=
  ∀ (ι : Type) [Countable ι] (X : ι → Type) [∀ i, MetricSpace (X i)],
    ExactFamily ι X ↔ EquiExactFamily ι X

end Audit.A3637s26
