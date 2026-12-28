import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s54

open MeasureTheory
open scoped BigOperators

def claim1_isFrame {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  Matrix.transpose X * X = 1

def claim1_isOrthogonal {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose Q * Q = 1

noncomputable def claim1_uniformFrameMeasure {n r : ℕ}
    (μ : Measure (Matrix (Fin n) (Fin r) ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
  μ {X | claim1_isFrame X} = 1 ∧
  (∀ Q : Matrix (Fin n) (Fin n) ℝ, claim1_isOrthogonal Q →
    Measure.map (fun X => Q * X) μ = μ)

noncomputable def claim1_randomOrthogonalModel {n r : ℕ}
    (μ : Measure (Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧
  claim1_uniformFrameMeasure (Measure.map (fun Z => Z.1) μ) ∧
  claim1_uniformFrameMeasure (Measure.map (fun Z => Z.2) μ)

noncomputable def claim1_rbar (n r : ℕ) : ℝ :=
  max (r : ℝ) (Real.log (n : ℝ))

noncomputable def claim1_randomOrthogonalEvent (n r : ℕ) (C : ℝ)
    (Z : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ) : Prop :=
  (∀ i : Fin n,
    (∑ k : Fin r, (Z.1 i k) ^ 2) ≤ C * claim1_rbar n r / (n : ℝ)) ∧
  (∀ i j : Fin n,
    |∑ k : Fin r, Z.1 i k * Z.2 j k| ≤
      C * Real.log (n : ℝ) * Real.sqrt (claim1_rbar n r) / (n : ℝ))

noncomputable def claim_1 : Prop :=
  ∃ K c : ℝ, 0 < K ∧ 0 < c ∧
  (∀ β : ℝ, ∃ N : ℕ, 0 < N ∧
    ∀ n r : ℕ, N ≤ n → r ≤ n →
      ∀ μ : Measure (Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ),
        claim1_randomOrthogonalModel μ →
          1 - c * (n : ℝ) ^ (-β) ≤
            ENNReal.toReal (μ {Z | claim1_randomOrthogonalEvent n r (K * β) Z}))

end Audit.A10219s54
