import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s36

open MeasureTheory Filter Topology

abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Joint (p q : ℕ) := Euc p × Euc q

noncomputable def distConst (d : ℕ) (α : ℝ) : ℝ :=
  2 * Real.rpow Real.pi ((d : ℝ) / 2) * Real.Gamma (1 - α / 2) /
    (α * Real.rpow 2 α * Real.Gamma (((d : ℝ) + α) / 2))

noncomputable def marginalX (p q : ℕ) (π : Measure (Joint p q)) : Measure (Euc p) :=
  MeasureTheory.Measure.map (fun z : Joint p q => z.1) π

noncomputable def marginalY (p q : ℕ) (π : Measure (Joint p q)) : Measure (Euc q) :=
  MeasureTheory.Measure.map (fun z : Joint p q => z.2) π

noncomputable def charFun (d : ℕ) (μ : Measure (Euc d)) (t : Euc d) : ℂ :=
  ∫ x : Euc d,
    Complex.exp (Complex.I * ((inner ℝ t x : ℝ) : ℂ)) ∂μ

noncomputable def charJoint (p q : ℕ) (π : Measure (Joint p q))
    (t : Euc p) (s : Euc q) : ℂ :=
  ∫ z : Joint p q,
    Complex.exp
      (Complex.I *
        (((inner ℝ t z.1 : ℝ) : ℂ) + ((inner ℝ s z.2 : ℝ) : ℂ))) ∂π

noncomputable def distanceCovSq (p q : ℕ) (α : ℝ)
    (π : Measure (Joint p q)) : ℝ :=
  (1 / (distConst p α * distConst q α)) *
    ∫ z : Joint p q,
      Complex.normSq
        (charJoint p q π z.1 z.2 -
          charFun p (marginalX p q π) z.1 *
            charFun q (marginalY p q π) z.2)
        / (Real.rpow ‖z.1‖ (α + (p : ℝ)) *
            Real.rpow ‖z.2‖ (α + (q : ℝ)))
      ∂(MeasureTheory.volume : Measure (Joint p q))

noncomputable def dCovAlpha (p q : ℕ) (α : ℝ)
    (π : Measure (Joint p q)) : ℝ :=
  Real.sqrt (distanceCovSq p q α π)

noncomputable def distPow {d n : ℕ} (α : ℝ)
    (x : Fin n → Euc d) (k l : Fin n) : ℝ :=
  Real.rpow ‖x k - x l‖ α

noncomputable def rowMean {d n : ℕ} (α : ℝ)
    (x : Fin n → Euc d) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, distPow α x k l

noncomputable def colMean {d n : ℕ} (α : ℝ)
    (x : Fin n → Euc d) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, distPow α x k l

noncomputable def grandMean {d n : ℕ} (α : ℝ)
    (x : Fin n → Euc d) : ℝ :=
  (1 / ((n : ℝ) * (n : ℝ))) *
    ∑ k : Fin n, ∑ l : Fin n, distPow α x k l

noncomputable def centeredDistPow {d n : ℕ} (α : ℝ)
    (x : Fin n → Euc d) (k l : Fin n) : ℝ :=
  distPow α x k l - rowMean α x k - colMean α x l + grandMean α x

noncomputable def empDCovSq {p q n : ℕ} (α : ℝ)
    (x : Fin n → Euc p) (y : Fin n → Euc q) : ℝ :=
  (1 / ((n : ℝ) * (n : ℝ))) *
    ∑ k : Fin n, ∑ l : Fin n,
      centeredDistPow α x k l * centeredDistPow α y k l

noncomputable def empDCovAlpha {p q n : ℕ} (α : ℝ)
    (x : Fin n → Euc p) (y : Fin n → Euc q) : ℝ :=
  Real.sqrt (empDCovSq α x y)

noncomputable def empS2Alpha {p q n : ℕ} (α : ℝ)
    (x : Fin n → Euc p) (y : Fin n → Euc q) : ℝ :=
  grandMean α x * grandMean α y

noncomputable def FiniteMoment (d : ℕ) (α : ℝ) (μ : Measure (Euc d)) : Prop :=
  MeasureTheory.Integrable
    (fun x : Euc d => Real.rpow ‖x‖ α) μ

noncomputable def FiniteAlphaMoments (p q : ℕ) (α : ℝ)
    (π : Measure (Joint p q)) : Prop :=
  FiniteMoment p α (marginalX p q π) ∧
    FiniteMoment q α (marginalY p q π)

noncomputable def IsIndependentLaw (p q : ℕ) (π : Measure (Joint p q)) : Prop :=
  π = MeasureTheory.Measure.prod (marginalX p q π) (marginalY p q π)

noncomputable def IsIIDSample (p q : ℕ) (π : Measure (Joint p q))
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    (Z : ℕ → Ω → Joint p q) : Prop :=
  ∀ n : ℕ,
    MeasureTheory.Measure.map
      (fun ω : Ω => fun k : Fin n => Z (k : ℕ) ω) P =
    MeasureTheory.Measure.pi (fun _ : Fin n => π)

noncomputable def WeakConvergesReal (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℕ → Ω → ℝ) (ρ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f →
    (∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) →
    Tendsto (fun n : ℕ => ∫ ω : Ω, f (F n ω) ∂P) atTop
      (𝓝 (∫ x : ℝ, f x ∂ρ))

noncomputable def HasWeakLimit (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℕ → Ω → ℝ) : Prop :=
  ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧
    WeakConvergesReal Ω P F ρ

noncomputable def TendstoInProbabilityAtTop (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℕ → Ω → ℝ) : Prop :=
  ∀ M : ℝ, 0 < M →
    Tendsto (fun n : ℕ => P {ω : Ω | F n ω < M}) atTop (𝓝 0)

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
  ∀ (α : ℝ), 0 < α → α < 2 →
  ∀ (π : Measure (Joint p q)), IsProbabilityMeasure π →
    FiniteAlphaMoments p q α π →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω),
      IsProbabilityMeasure P →
      ∀ Z : ℕ → Ω → Joint p q,
        IsIIDSample p q π Ω P Z →
        (∀ᵐ ω ∂P,
          Tendsto
            (fun n : ℕ =>
              empDCovAlpha α
                (fun k : Fin n => (Z (k : ℕ) ω).1)
                (fun k : Fin n => (Z (k : ℕ) ω).2))
            atTop (𝓝 (dCovAlpha p q α π))) ∧
        (IsIndependentLaw p q π →
          HasWeakLimit Ω P
            (fun n : ℕ => fun ω : Ω =>
              (n : ℝ) *
                empDCovSq α
                  (fun k : Fin n => (Z (k : ℕ) ω).1)
                  (fun k : Fin n => (Z (k : ℕ) ω).2))) ∧
        (¬ IsIndependentLaw p q π →
          TendstoInProbabilityAtTop Ω P
            (fun n : ℕ => fun ω : Ω =>
              ((n : ℝ) *
                empDCovSq α
                  (fun k : Fin n => (Z (k : ℕ) ω).1)
                  (fun k : Fin n => (Z (k : ℕ) ω).2)) /
                empS2Alpha α
                  (fun k : Fin n => (Z (k : ℕ) ω).1)
                  (fun k : Fin n => (Z (k : ℕ) ω).2)))

end Audit.A10234s36
