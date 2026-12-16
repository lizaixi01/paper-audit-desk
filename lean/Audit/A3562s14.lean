import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s14

def boxDot (d : ℕ) (M N : Fin d → ℝ) (w : Fin d → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  { v | ∃ n : Fin d → ℤ, (∀ i, M i ≤ (n i : ℝ)) ∧ (∀ i, (n i : ℝ) ≤ N i) ∧
      v = ∑ i, (n i : ℝ) • w i }

def claim_1 : Prop :=
  ∃ C : ℝ, C > 0 ∧
  ∀ (d : ℕ),
  ∀ (B : Set (EuclideanSpace ℝ (Fin d))),
  B.Nonempty → IsOpen B → Convex ℝ B → (∀ x ∈ B, -x ∈ B) → Bornology.IsBounded B →
  ∀ (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d))),
  (∃ ε > 0, ∀ v ∈ Γ, v ≠ 0 → ε ≤ ‖v‖) →
  (∃ w₀ : Fin d → Γ, LinearIndependent ℝ (fun i => (w₀ i : EuclideanSpace ℝ (Fin d)))) →
  ∃ (w : Fin d → Γ) (N : Fin d → ℕ+),
    LinearIndependent ℝ (fun i => (w i : EuclideanSpace ℝ (Fin d))) ∧
    boxDot d (fun i => -(N i : ℝ)) (fun i => (N i : ℝ)) (fun i => (w i : EuclideanSpace ℝ (Fin d))) ⊆
      B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ∧
    B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆
      boxDot d (fun i => -(d ^ (C * d) * (N i : ℝ))) (fun i => d ^ (C * d) * (N i : ℝ))
        (fun i => (w i : EuclideanSpace ℝ (Fin d)))

end Audit.A3562s14
