import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s39

noncomputable def gaussianVarianceMeasure (v : ℝ) : MeasureTheory.Measure ℝ :=
  if 0 < v then
    MeasureTheory.Measure.withDensity MeasureTheory.volume
      (fun x : ℝ =>
        ENNReal.ofReal
          ((Real.sqrt (2 * Real.pi * v))⁻¹ *
            Real.exp (-x ^ 2 / (2 * v))))
  else
    MeasureTheory.Measure.dirac 0

noncomputable def gaussianMatrixMeasure (N : ℕ) :
    MeasureTheory.Measure ((Fin N × Fin N) → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin N × Fin N =>
      gaussianVarianceMeasure ((N : ℝ)⁻¹))

noncomputable def complexCharPoly {N : ℕ}
    (X : Fin N × Fin N → ℝ) : Polynomial ℂ :=
  Polynomial.map (algebraMap ℝ ℂ)
    (Matrix.charpoly (Matrix.of (fun i j : Fin N => X (i, j))))

noncomputable def gramMatrix {N : ℕ}
    (X : Fin N × Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of (fun i j : Fin N => X (i, j))
  M.transpose * M

noncomputable def eigenEmpirical (N : ℕ)
    (X : Fin N × Fin N → ℝ) (φ : ℂ → ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    Multiset.sum (Multiset.map φ (complexCharPoly X).roots)

noncomputable def squaredSingularEmpirical (N : ℕ)
    (X : Fin N × Fin N → ℝ) (φ : ℝ → ℝ) : ℝ :=
  (1 / (N : ℝ)) *
    Multiset.sum
      (Multiset.map φ (Matrix.charpoly (gramMatrix X)).roots)

noncomputable def diskTarget (φ : ℂ → ℝ) : ℝ :=
  Real.pi⁻¹ *
    ∫ p : ℝ × ℝ,
      (if p.1 ^ 2 + p.2 ^ 2 ≤ 1 then
        φ (⟨p.1, p.2⟩ : ℂ)
      else
        0) ∂MeasureTheory.volume

noncomputable def mpTarget (φ : ℝ → ℝ) : ℝ :=
  ∫ x : ℝ,
    (if 0 < x ∧ x < 4 then
      φ x * (1 / (2 * Real.pi * x)) * Real.sqrt (x * (4 - x))
    else
      0) ∂MeasureTheory.volume

def BoundedContinuousTest {α : Type*} [TopologicalSpace α]
    (φ : α → ℝ) : Prop :=
  Continuous φ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : α, |φ x| ≤ C

def claim_1 : Prop :=
  (∀ φ : ℂ → ℝ, BoundedContinuousTest φ →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ N0 : ℕ, 1 ≤ N0 ∧
        ∀ N : ℕ, N0 ≤ N →
          gaussianMatrixMeasure N
            {X : Fin N × Fin N → ℝ |
              ε ≤ |eigenEmpirical N X φ - diskTarget φ|} ≤
          ENNReal.ofReal δ)
  ∧
  (∀ φ : ℝ → ℝ, BoundedContinuousTest φ →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ N0 : ℕ, 1 ≤ N0 ∧
        ∀ N : ℕ, N0 ≤ N →
          gaussianMatrixMeasure N
            {X : Fin N × Fin N → ℝ |
              ε ≤ |squaredSingularEmpirical N X φ - mpTarget φ|} ≤
          ENNReal.ofReal δ)

end Audit.A10265s39
