import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s4

open scoped BigOperators

noncomputable def barR (n r : ℕ) : ℝ :=
  max (r : ℝ) (Real.log (n : ℝ))

noncomputable def rowProjectionNormSq {n r : ℕ}
    (U : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  ∑ k : Fin r, (U i k) ^ 2

noncomputable def crossGramEntryAbs {n r : ℕ}
    (U V : Matrix (Fin n) (Fin r) ℝ) (i j : Fin n) : ℝ :=
  |(∑ k : Fin r, U i k * V j k)|

def IsUniformStiefelMeasure {n r : ℕ}
    (μ : MeasureTheory.Measure (Matrix (Fin n) (Fin r) ℝ)) : Prop :=
  μ Set.univ = 1 ∧
  μ {U : Matrix (Fin n) (Fin r) ℝ | Matrix.transpose U * U = 1} = 1 ∧
  (∀ A : Matrix (Fin n) (Fin n) ℝ, Matrix.transpose A * A = 1 →
    MeasureTheory.Measure.map
      (fun U : Matrix (Fin n) (Fin r) ℝ => A * U) μ = μ) ∧
  (∀ Q : Matrix (Fin r) (Fin r) ℝ, Matrix.transpose Q * Q = 1 →
    MeasureTheory.Measure.map
      (fun U : Matrix (Fin n) (Fin r) ℝ => U * Q) μ = μ)

def IsRandomOrthogonalPair {n r : ℕ}
    (μ : MeasureTheory.Measure
      (Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ)) : Prop :=
  μ Set.univ = 1 ∧
  IsUniformStiefelMeasure
    (MeasureTheory.Measure.map
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ => p.1) μ) ∧
  IsUniformStiefelMeasure
    (MeasureTheory.Measure.map
      (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ => p.2) μ)

def claim_1 : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ (n r : ℕ), 1 ≤ n → r ≤ n →
      ∀ μ : MeasureTheory.Measure
        (Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ),
        IsRandomOrthogonalPair μ →
        (1 - c * Real.log (n : ℝ) / (n : ℝ) ^ 3) ≤
          (μ {p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin n) (Fin r) ℝ |
            (∀ i : Fin n,
              rowProjectionNormSq p.1 i ≤ C * barR n r / (n : ℝ)) ∧
            (∀ i j : Fin n,
              crossGramEntryAbs p.1 p.2 i j ≤
                C * Real.log (n : ℝ) * Real.sqrt (barR n r) / (n : ℝ))}).toReal

end Audit.A10219s4
