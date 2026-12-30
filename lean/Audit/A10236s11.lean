import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s11

noncomputable def stdNormal : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity fun x : ℝ =>
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((-(x ^ 2)) / 2))

def isStdGaussianMatrix {n p : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) : Prop :=
  (∀ (i : Fin n) (j : Fin p), Measurable (fun ω => Z ω i j)) ∧
  ∀ (s : Fin n → Fin p → Set ℝ), (∀ i j, MeasurableSet (s i j)) →
    P {ω : Ω | ∀ i j, Z ω i j ∈ s i j} =
      (Finset.univ : Finset (Fin n)).prod fun i =>
        (Finset.univ : Finset (Fin p)).prod fun j => stdNormal (s i j)

noncomputable def nthEigenvalue {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) : ℝ :=
  sInf {x : ℝ | ∃ e : Fin n → ℝ, Monotone e ∧
    M.charpoly = (Finset.univ : Finset (Fin n)).prod
      (fun i => (Polynomial.X : Polynomial ℝ) - Polynomial.C (e i)) ∧
    x = e k}

def isMedian {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) (m : ℝ) : Prop :=
  ENNReal.ofReal (1 / 2 : ℝ) ≤ P {ω : Ω | X ω ≤ m} ∧
  ENNReal.ofReal (1 / 2 : ℝ) ≤ P {ω : Ω | m ≤ X ω}

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n p : ℕ), 0 < n → n ≤ p →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] (Z : Ω → Matrix (Fin n) (Fin p) ℝ),
        isStdGaussianMatrix P Z →
        ∀ (k : Fin n),
          let lam : Ω → ℝ := fun ω => nthEigenvalue ((p : ℝ)⁻¹ • (Z ω * (Z ω).transpose)) k
          let sqrtLam : Ω → ℝ := fun ω => Real.sqrt (lam ω)
          (∀ r : ℝ, 0 < r →
            P {ω : Ω | r < |sqrtLam ω - MeasureTheory.integral P sqrtLam|} ≤
              ENNReal.ofReal (C * Real.exp (-((p : ℝ) * r ^ 2 / C)))) ∧
          (∀ m : ℝ, isMedian P sqrtLam m → ∀ r : ℝ, 0 < r →
            P {ω : Ω | r < |sqrtLam ω - m|} ≤
              ENNReal.ofReal (C * Real.exp (-((p : ℝ) * r ^ 2 / C))))

end Audit.A10236s11
