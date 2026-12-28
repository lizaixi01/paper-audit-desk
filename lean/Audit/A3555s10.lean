import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s10

def HyperplaneNull (d : ℕ) (mu : MeasureTheory.Measure (Fin d → ℝ)) : Prop :=
  ∀ (φ : (Fin d → ℝ) →ₗ[ℝ] ℝ) (c : ℝ),
    φ ≠ 0 → mu {x : Fin d → ℝ | φ x = c} = 0

def HomogeneousTuple (d : ℕ) (q : Fin d → ℝ) (k : ℕ)
    (A : Fin k → Set (Fin d → ℝ)) (idx : Fin (d + 1) → Fin k) : Prop :=
  (∀ v : Fin (d + 1) → (Fin d → ℝ),
    (∀ j : Fin (d + 1), v j ∈ A (idx j)) →
    q ∈ convexHull ℝ (Set.range v)) ∨
  (∀ v : Fin (d + 1) → (Fin d → ℝ),
    (∀ j : Fin (d + 1), v j ∈ A (idx j)) →
    q ∉ convexHull ℝ (Set.range v))

def MeasurableEquipartition (d k : ℕ)
    (mu : MeasureTheory.Measure (Fin d → ℝ))
    (A : Fin k → Set (Fin d → ℝ)) : Prop :=
  (∀ i : Fin k, MeasurableSet (A i)) ∧
  (∀ i : Fin k, A i ≠ ∅) ∧
  (∀ i j : Fin k, i ≠ j → A i ∩ A j = ∅) ∧
  (∀ x : Fin d → ℝ, ∃ i : Fin k, x ∈ A i) ∧
  (∀ i j : Fin k, mu (A i) = mu (A j))

def claim_1 : Prop :=
  ∀ (d : ℕ), 0 < d →
  ∀ (eps : ℝ), 0 < eps →
  ∃ (K : ℕ), 0 < K ∧ d + 1 ≤ K ∧
    ∀ (k : ℕ), K ≤ k →
    ∀ (q : Fin d → ℝ) (mu : MeasureTheory.Measure (Fin d → ℝ)),
      MeasureTheory.IsFiniteMeasure mu →
      HyperplaneNull d mu →
      ∃ A : Fin k → Set (Fin d → ℝ),
        MeasurableEquipartition d k mu A ∧
        (((Nat.card (Subtype (fun idx : Fin (d + 1) → Fin k =>
            Function.Injective idx ∧
              ¬ HomogeneousTuple d q k A idx)) : ℕ) : ℝ) ≤
          eps * ((Nat.card (Subtype (fun idx : Fin (d + 1) → Fin k =>
            Function.Injective idx)) : ℕ) : ℝ))

end Audit.A3555s10
