import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s22

def AffineLine2 (L : Set (Fin 2 → ℝ)) : Prop :=
  ∃ p : Fin 2 → ℝ,
    ∃ v : Fin 2 → ℝ,
      v ≠ 0 ∧ L = {x : Fin 2 → ℝ | ∃ t : ℝ, x = p + t • v}

def HomogeneousTriple2
    (q : Fin 2 → ℝ)
    (S0 S1 S2 : Set (Fin 2 → ℝ)) : Prop :=
  (∀ x0 : (Fin 2 → ℝ), x0 ∈ S0 →
    ∀ x1 : (Fin 2 → ℝ), x1 ∈ S1 →
    ∀ x2 : (Fin 2 → ℝ), x2 ∈ S2 →
      q ∈ convexHull ℝ ({x0, x1, x2} : Set (Fin 2 → ℝ))) ∨
  (∀ x0 : (Fin 2 → ℝ), x0 ∈ S0 →
    ∀ x1 : (Fin 2 → ℝ), x1 ∈ S1 →
    ∀ x2 : (Fin 2 → ℝ), x2 ∈ S2 →
      q ∉ convexHull ℝ ({x0, x1, x2} : Set (Fin 2 → ℝ)))

def claim_1 : Prop :=
  ∀ (ε : ℝ) (k : ℕ),
    0 < ε →
    (12 / ε + 1 ≤ (k : ℝ)) →
    ∀ (μ : MeasureTheory.Measure (Fin 2 → ℝ)),
      μ Set.univ < ⊤ →
      (∀ L : Set (Fin 2 → ℝ), AffineLine2 L → μ L = 0) →
      ∀ q : (Fin 2 → ℝ),
        ∃ A : Fin k → Set (Fin 2 → ℝ),
          (∀ i, MeasurableSet (A i)) ∧
          (∀ i j, i ≠ j → A i ∩ A j = ∅) ∧
          (⋃ i : Fin k, A i) = Set.univ ∧
          (∀ i j, μ (A i) = μ (A j)) ∧
          (Nat.card
              ({t : Fin k × (Fin k × Fin k) //
                t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
                ¬ HomogeneousTriple2 q (A t.1) (A t.2.1) (A t.2.2)}) : ℝ) ≤
            ε * ((k * (k - 1) * (k - 2) : ℕ) : ℝ)

end Audit.A3555s22
