import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s8

noncomputable def eucNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ 2)

noncomputable def rowMean {n d : ℕ} (x : Fin n → Fin d → ℝ) (k : Fin n) : ℝ :=
  (∑ l : Fin n, eucNorm (x k - x l)) / (n : ℝ)

noncomputable def colMean {n d : ℕ} (x : Fin n → Fin d → ℝ) (l : Fin n) : ℝ :=
  (∑ k : Fin n, eucNorm (x k - x l)) / (n : ℝ)

noncomputable def grandMean {n d : ℕ} (x : Fin n → Fin d → ℝ) : ℝ :=
  (∑ k : Fin n, ∑ l : Fin n, eucNorm (x k - x l)) / ((n : ℝ) ^ 2)

noncomputable def centeredDist {n d : ℕ} (x : Fin n → Fin d → ℝ) (k l : Fin n) : ℝ :=
  eucNorm (x k - x l) - rowMean x k - colMean x l + grandMean x

noncomputable def empiricalDCovSq {n p q : ℕ}
    (x : Fin n → Fin p → ℝ) (y : Fin n → Fin q → ℝ) : ℝ :=
  (∑ k : Fin n, ∑ l : Fin n, centeredDist x k l * centeredDist y k l) / ((n : ℝ) ^ 2)

noncomputable def sampleS2 {n p q : ℕ}
    (x : Fin n → Fin p → ℝ) (y : Fin n → Fin q → ℝ) : ℝ :=
  ((∑ k : Fin n, ∑ l : Fin n, eucNorm (x k - x l)) / ((n : ℝ) ^ 2)) *
  ((∑ k : Fin n, ∑ l : Fin n, eucNorm (y k - y l)) / ((n : ℝ) ^ 2))

noncomputable def sampleStat {p q : ℕ} (n : ℕ)
    (s : Fin n → (Fin p → ℝ) × (Fin q → ℝ)) : ℝ :=
  (n : ℝ) *
    empiricalDCovSq (fun k : Fin n => (s k).1) (fun k : Fin n => (s k).2) /
  sampleS2 (fun k : Fin n => (s k).1) (fun k : Fin n => (s k).2)

noncomputable def stdNormalMeasure : MeasureTheory.Measure ℝ :=
  ProbabilityTheory.gaussianReal 0 1

noncomputable def WeakConverges (μs : ℕ → MeasureTheory.Measure ℝ)
    (ν : MeasureTheory.Measure ℝ) : Prop :=
  ∀ (f : ℝ → ℝ), Continuous f →
    (∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) →
    Filter.Tendsto (fun n : ℕ => ∫ x, f x ∂(μs n))
      Filter.atTop (nhds (∫ x, f x ∂ν))

noncomputable def ConvergesInDistribution {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (T : ℕ → Ω → ℝ)
    (ν : MeasureTheory.Measure ℝ) : Prop :=
  WeakConverges (fun n : ℕ => μ.map (T n)) ν

noncomputable def TendstoInProbabilityToInfinity {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (T : ℕ → Ω → ℝ) : Prop :=
  ∀ M : ℝ, Filter.Tendsto
    (fun n : ℕ => (μ {ω : Ω | M ≤ T n ω}).toReal)
    Filter.atTop (nhds (1 : ℝ))

noncomputable def IsGaussianQuadraticForm {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (Q : Ω → ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
  Measurable Q ∧
  (∀ᵐ ω ∂μ, 0 ≤ Q ω) ∧
  MeasureTheory.Integrable Q μ ∧
  (∫ ω, Q ω ∂μ) = 1 ∧
  ∃ (lam : ℕ → ℝ) (Z : ℕ → Ω → ℝ),
    (∀ j : ℕ, 0 ≤ lam j) ∧
    (∀ j : ℕ, Measurable (Z j)) ∧
    (∀ j : ℕ, μ.map (Z j) = stdNormalMeasure) ∧
    ProbabilityTheory.iIndepFun Z μ ∧
    (∀ᵐ ω ∂μ, Summable (fun j : ℕ => lam j * (Z j ω) ^ 2)) ∧
    (∀ᵐ ω ∂μ, Q ω = (∑' j : ℕ, lam j * (Z j ω) ^ 2))

noncomputable def IsGaussianQuadraticFormMeasure
    (ν : MeasureTheory.Measure ℝ) : Prop :=
  ∃ (Ω : Type) (m : MeasurableSpace Ω),
    letI : MeasurableSpace Ω := m
    ∃ (μ : MeasureTheory.Measure Ω) (Q : Ω → ℝ),
      IsGaussianQuadraticForm μ Q ∧ ν = μ.map Q

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
  ∀ (X : Ω → Fin p → ℝ) (Y : Ω → Fin q → ℝ)
    (S : (n : ℕ) → Fin n → Ω → (Fin p → ℝ) × (Fin q → ℝ)),
    Measurable X →
    Measurable Y →
    MeasureTheory.Integrable (fun ω : Ω => eucNorm (X ω) + eucNorm (Y ω)) μ →
    (∀ (n : ℕ) (k : Fin n), Measurable (S n k)) →
    (∀ n : ℕ, ProbabilityTheory.iIndepFun (fun k : Fin n => S n k) μ) →
    (∀ (n : ℕ) (k : Fin n),
      μ.map (S n k) = μ.map (fun ω : Ω => (X ω, Y ω))) →
    ((ProbabilityTheory.IndepFun X Y μ) →
      ∃ ν : MeasureTheory.Measure ℝ,
        IsGaussianQuadraticFormMeasure ν ∧
        ConvergesInDistribution μ
          (fun (n : ℕ) (ω : Ω) => sampleStat n (fun k : Fin n => S n k ω)) ν) ∧
    ((¬ ProbabilityTheory.IndepFun X Y μ) →
      TendstoInProbabilityToInfinity μ
        (fun (n : ℕ) (ω : Ω) => sampleStat n (fun k : Fin n => S n k ω)))

end Audit.A10234s8
