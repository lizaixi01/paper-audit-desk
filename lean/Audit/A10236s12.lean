import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s12

noncomputable def standardGaussianMeasure : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.withDensity MeasureTheory.volume
    (fun x : ℝ => ENNReal.ofReal (Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)))

noncomputable def gaussianMatrixMeasure (n p : ℕ) :
    MeasureTheory.Measure (Matrix (Fin n) (Fin p) ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin n =>
      MeasureTheory.Measure.pi (fun _ : Fin p => standardGaussianMeasure))

noncomputable def rayleighAt {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  ((Finset.univ : Finset (Fin n)).sum
    (fun i => v i *
      ((Finset.univ : Finset (Fin n)).sum (fun j => A i j * v j)))) /
  ((Finset.univ : Finset (Fin n)).sum (fun i => v i * v i))

noncomputable def rayleighMax {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ r = rayleighAt A v}

noncomputable def rayleighMin {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ r = rayleighAt A v}

noncomputable def scaledSampleCovariance {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    ((p : ℝ)⁻¹) *
      ((Finset.univ : Finset (Fin p)).sum (fun k => A i k * A j k))

noncomputable def largestEigenvalueScaled {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  rayleighMax (scaledSampleCovariance A)

noncomputable def smallestEigenvalueScaled {n p : ℕ}
    (A : Matrix (Fin n) (Fin p) ℝ) : ℝ :=
  rayleighMin (scaledSampleCovariance A)

noncomputable def medianReal {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (X : α → ℝ) : ℝ :=
  sInf {t : ℝ | ((1 : ENNReal) / 2) ≤ μ {x : α | X x ≤ t}}

noncomputable def medianLargestEigenvalue (n p : ℕ) : ℝ :=
  medianReal (gaussianMatrixMeasure n p)
    (fun A : Matrix (Fin n) (Fin p) ℝ =>
      Real.sqrt (largestEigenvalueScaled A))

noncomputable def expectedSmallestEigenvalue (n p : ℕ) : ℝ :=
  MeasureTheory.integral (gaussianMatrixMeasure n p)
    (fun A : Matrix (Fin n) (Fin p) ℝ =>
      Real.sqrt (smallestEigenvalueScaled A))

def claim_1 : Prop :=
  ∀ (γ : ℝ), 1 < γ → ∀ (pseq : ℕ → ℕ),
    Filter.Tendsto
      (fun n : ℕ => (pseq n : ℝ) / (n : ℝ))
      Filter.atTop (nhds γ) →
    (Filter.Tendsto
      (fun n : ℕ => medianLargestEigenvalue n (pseq n))
      Filter.atTop
      (nhds (1 + (1 : ℝ) / Real.sqrt γ))) ∧
    (Filter.liminf
      (fun n : ℕ => expectedSmallestEigenvalue n (pseq n))
      Filter.atTop ≥ 1 - (1 : ℝ) / Real.sqrt γ)

end Audit.A10236s12
