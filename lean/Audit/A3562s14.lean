import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3562s14

def BoxSum {d : ℕ} (M N : Fin d → ℝ) (w : Fin d → EuclideanSpace ℝ (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ m : Fin d → ℤ,
    (∀ i, M i ≤ (m i : ℝ) ∧ (m i : ℝ) ≤ N i) ∧
    x = ∑ i, (m i : ℝ) • w i}

def claim_1 : Prop :=
  ∀ (d : ℕ) (B : Set (EuclideanSpace ℝ (Fin d)))
    (Γ : AddSubgroup (EuclideanSpace ℝ (Fin d))),
    IsOpen B →
    Bornology.IsBounded B →
    Convex ℝ B →
    (∀ x ∈ B, -x ∈ B) →
    Submodule.span ℝ (Γ : Set (EuclideanSpace ℝ (Fin d))) = ⊤ →
    ∃ C : ℝ,
      0 < C ∧
      ∃ (w : Fin d → EuclideanSpace ℝ (Fin d)) (N : Fin d → ℕ),
        (∀ i, w i ∈ Γ) →
        LinearIndependent ℝ w →
        (∀ i, 0 < N i) →
        BoxSum (fun i => -(N i : ℝ)) (fun i => (N i : ℝ)) w ⊆
            B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ∧
          B ∩ (Γ : Set (EuclideanSpace ℝ (Fin d))) ⊆
            BoxSum (fun i => -((d : ℝ) ^ (C * d)) * (N i : ℝ))
              (fun i => ((d : ℝ) ^ (C * d)) * (N i : ℝ)) w

end Audit.A3562s14
