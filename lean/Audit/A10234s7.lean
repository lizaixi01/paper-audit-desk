import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s7

open MeasureTheory Filter Topology
open scoped BigOperators

abbrev DCJoint (p q : ℕ) := (Fin p → ℝ) × (Fin q → ℝ)

abbrev DCProcess (p q : ℕ) := (Fin p → ℝ) → (Fin q → ℝ) → ℂ

noncomputable def dcDot {d : ℕ} (t x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, t i * x i

noncomputable def dcNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, (x i) ^ (2 : ℕ))

noncomputable def dcRealToComplex (x : ℝ) : ℂ := x

noncomputable def dcCharFun (d : ℕ) (μ : Measure (Fin d → ℝ)) (t : Fin d → ℝ) : ℂ :=
  ∫ x : Fin d → ℝ, Complex.exp (Complex.I * dcRealToComplex (dcDot t x)) ∂μ

noncomputable def dcC (d : ℕ) : ℝ :=
  Real.rpow Real.pi ((1 + (d : ℝ)) / 2) /
    Real.Gamma ((1 + (d : ℝ)) / 2)

noncomputable def dcWeight (p q : ℕ) (t : Fin p → ℝ) (s : Fin q → ℝ) : ℝ :=
  1 / (dcC p * dcC q * Real.rpow (dcNorm t) (1 + (p : ℝ)) *
    Real.rpow (dcNorm s) (1 + (q : ℝ)))

noncomputable def dcLebesgueFin (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => (volume : Measure ℝ))

noncomputable def dcLebesgueJoint (p q : ℕ) : Measure (DCJoint p q) :=
  (dcLebesgueFin p).prod (dcLebesgueFin q)

noncomputable def dcWeightedNormSq (p q : ℕ) (z : DCProcess p q) : ℝ :=
  ∫ u : DCJoint p q,
    Complex.normSq (z (u.1) (u.2)) * dcWeight p q (u.1) (u.2)
      ∂(dcLebesgueJoint p q)

noncomputable def dcCovarianceKernel (p q : ℕ)
    (μX : Measure (Fin p → ℝ)) (μY : Measure (Fin q → ℝ))
    (u v : DCJoint p q) : ℂ :=
  (dcCharFun p μX ((u.1) - (v.1)) -
      dcCharFun p μX (u.1) * star (dcCharFun p μX (v.1))) *
    (dcCharFun q μY ((u.2) - (v.2)) -
      dcCharFun q μY (u.2) * star (dcCharFun q μY (v.2)))

noncomputable def dcSampleA {p q n : ℕ}
    (sample : Fin n → DCJoint p q) (k l : Fin n) : ℝ :=
  dcNorm ((sample k).1 - (sample l).1)

noncomputable def dcSampleB {p q n : ℕ}
    (sample : Fin n → DCJoint p q) (k l : Fin n) : ℝ :=
  dcNorm ((sample k).2 - (sample l).2)

noncomputable def dcRowMeanA {p q n : ℕ}
    (sample : Fin n → DCJoint p q) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, dcSampleA sample k l

noncomputable def dcColMeanA {p q n : ℕ}
    (sample : Fin n → DCJoint p q) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, dcSampleA sample k l

noncomputable def dcGrandMeanA {p q n : ℕ}
    (sample : Fin n → DCJoint p q) : ℝ :=
  (1 / ((n : ℝ) ^ (2 : ℕ))) *
    ∑ k : Fin n, ∑ l : Fin n, dcSampleA sample k l

noncomputable def dcRowMeanB {p q n : ℕ}
    (sample : Fin n → DCJoint p q) (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, dcSampleB sample k l

noncomputable def dcColMeanB {p q n : ℕ}
    (sample : Fin n → DCJoint p q) (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, dcSampleB sample k l

noncomputable def dcGrandMeanB {p q n : ℕ}
    (sample : Fin n → DCJoint p q) : ℝ :=
  (1 / ((n : ℝ) ^ (2 : ℕ))) *
    ∑ k : Fin n, ∑ l : Fin n, dcSampleB sample k l

noncomputable def dcCenteredA {p q n : ℕ}
    (sample : Fin n → DCJoint p q) (k l : Fin n) : ℝ :=
  dcSampleA sample k l - dcRowMeanA sample k - dcColMeanA sample l +
    dcGrandMeanA sample

noncomputable def dcCenteredB {p q n : ℕ}
    (sample : Fin n → DCJoint p q) (k l : Fin n) : ℝ :=
  dcSampleB sample k l - dcRowMeanB sample k - dcColMeanB sample l +
    dcGrandMeanB sample

noncomputable def dcEmpiricalDCovSq (p q n : ℕ)
    (sample : Fin n → DCJoint p q) : ℝ :=
  (1 / ((n : ℝ) ^ (2 : ℕ))) *
    ∑ k : Fin n, ∑ l : Fin n,
      dcCenteredA sample k l * dcCenteredB sample k l

noncomputable def dcEmpiricalLaw (p q n : ℕ)
    (μ : Measure (DCJoint p q)) : Measure ℝ :=
  Measure.map
    (fun sample : Fin n → DCJoint p q =>
      (n : ℝ) * dcEmpiricalDCovSq p q n sample)
    (Measure.pi (fun _ : Fin n => μ))

noncomputable def dcLawProcessNorm (p q : ℕ)
    (ν : Measure (DCProcess p q)) : Measure ℝ :=
  Measure.map (fun z : DCProcess p q => dcWeightedNormSq p q z) ν

noncomputable def dcFirstMomentFinite (p q : ℕ)
    (μ : Measure (DCJoint p q)) : Prop :=
  Integrable (fun z : DCJoint p q => dcNorm (z.1) + dcNorm (z.2)) μ

noncomputable def dcRealCombination (p q k : ℕ)
    (u : Fin k → DCJoint p q) (a b : Fin k → ℝ)
    (z : DCProcess p q) : ℝ :=
  ∑ i : Fin k,
    (a i * (z ((u i).1) ((u i).2)).re +
      b i * (z ((u i).1) ((u i).2)).im)

noncomputable def dcCombinationVariance (p q k : ℕ)
    (u : Fin k → DCJoint p q) (a b : Fin k → ℝ)
    (ν : Measure (DCProcess p q)) : ℝ :=
  ∫ z : DCProcess p q,
    (dcRealCombination p q k u a b z) ^ (2 : ℕ) ∂ν

noncomputable def dcIsGaussianProcessWithCovariance (p q : ℕ)
    (μX : Measure (Fin p → ℝ)) (μY : Measure (Fin q → ℝ))
    (ν : Measure (DCProcess p q)) : Prop :=
  IsProbabilityMeasure ν ∧
  (∀ u : DCJoint p q,
    Integrable (fun z : DCProcess p q => z (u.1) (u.2)) ν) ∧
  (∀ u : DCJoint p q,
    (∫ z : DCProcess p q, z (u.1) (u.2) ∂ν) = 0) ∧
  (∀ u v : DCJoint p q,
    Integrable (fun z : DCProcess p q =>
      z (u.1) (u.2) * star (z (v.1) (v.2))) ν) ∧
  (∀ u v : DCJoint p q,
    (∫ z : DCProcess p q,
      z (u.1) (u.2) * star (z (v.1) (v.2)) ∂ν) =
      dcCovarianceKernel p q μX μY u v) ∧
  (∀ᵐ z ∂ν, ∀ u : DCJoint p q,
    z (-(u.1)) (-(u.2)) = star (z (u.1) (u.2))) ∧
  (∀ (k : ℕ) (u : Fin k → DCJoint p q) (a b : Fin k → ℝ),
    Integrable (fun z : DCProcess p q =>
      (dcRealCombination p q k u a b z) ^ (2 : ℕ)) ν ∧
    (∀ s : ℝ,
      (∫ z : DCProcess p q,
        Complex.exp (Complex.I *
          dcRealToComplex (s * dcRealCombination p q k u a b z)) ∂ν) =
        Complex.exp (-dcRealToComplex
          ((s ^ (2 : ℕ) * dcCombinationVariance p q k u a b ν) / 2)))) ∧
  (∀ᵐ z ∂ν,
    Integrable (fun u : DCJoint p q =>
      Complex.normSq (z (u.1) (u.2)) * dcWeight p q (u.1) (u.2))
      (dcLebesgueJoint p q))

noncomputable def dcWeakConvergesReal (μn : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) →
    Tendsto (fun n : ℕ => ∫ x : ℝ, f x ∂(μn n)) atTop
      (𝓝 (∫ x : ℝ, f x ∂μ))

def claim_1 : Prop :=
  ∀ (p q : ℕ), 0 < p → 0 < q →
  ∀ (μX : Measure (Fin p → ℝ)) (μY : Measure (Fin q → ℝ))
    (μ : Measure (DCJoint p q)),
    IsProbabilityMeasure μX →
    IsProbabilityMeasure μY →
    μ = μX.prod μY →
    dcFirstMomentFinite p q μ →
    ∀ (ν : Measure (DCProcess p q)),
      dcIsGaussianProcessWithCovariance p q μX μY ν →
      dcWeakConvergesReal
        (fun n : ℕ => dcEmpiricalLaw p q n μ)
        (dcLawProcessNorm p q ν)

end Audit.A10234s7
