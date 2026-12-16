import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3221s3

open MeasureTheory ProbabilityTheory

noncomputable def gaussianPdf (σ : ℝ) (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(p : ℝ) / 2) * Real.exp (-(∑ i, (x i) ^ 2) / (2 * σ ^ 2))

noncomputable def sampledGaussianDensity (D : Type*) (n p : ℕ)
    (f : D → EuclideanSpace ℝ (Fin p)) (q σ : ℝ) (d : Fin n → D)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ J : Finset (Fin n),
    q ^ J.card * (1 - q) ^ (n - J.card) *
      gaussianPdf σ p (x - ∑ i ∈ J, f (d i))

noncomputable def sampledGaussianMeasure (D : Type*) (n p : ℕ)
    (f : D → EuclideanSpace ℝ (Fin p)) (q σ : ℝ) (d : Fin n → D) :
    Measure (EuclideanSpace ℝ (Fin p)) :=
  volume.withDensity (fun x => ENNReal.ofReal (sampledGaussianDensity D n p f q σ d x))

noncomputable def privacyLossC (D : Type*) (n p : ℕ)
    (f : D → EuclideanSpace ℝ (Fin p)) (q σ : ℝ) (d d' : Fin n → D)
    (o : EuclideanSpace ℝ (Fin p)) : ℝ :=
  Real.log (sampledGaussianDensity D n p f q σ d o /
    sampledGaussianDensity D n p f q σ d' o)

noncomputable def logMomentAt (D : Type*) (n p : ℕ)
    (f : D → EuclideanSpace ℝ (Fin p)) (q σ : ℝ) (lam : ℕ) (d d' : Fin n → D) : ℝ :=
  Real.log (∫ o, Real.exp ((lam : ℝ) * privacyLossC D n p f q σ d d' o)
    ∂(sampledGaussianMeasure D n p f q σ d))

noncomputable def logMoment (D : Type*) (n p : ℕ)
    (f : D → EuclideanSpace ℝ (Fin p)) (q σ : ℝ) (lam : ℕ) : ℝ :=
  ⨆ (d : Fin n → D) (d' : Fin n → D)
    (_ : ∃ i : Fin n, ∀ j : Fin n, j ≠ i → d j = d' j),
    logMomentAt D n p f q σ lam d d'

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (D : Type*) (n p : ℕ) (f : D → EuclideanSpace ℝ (Fin p)) (q σ : ℝ) (lam : ℕ),
      (∀ x : D, ‖f x‖ ≤ 1) →
      1 ≤ σ →
      0 < q →
      q < 1 / (16 * σ) →
      0 < lam →
      (lam : ℝ) ≤ σ ^ 2 * Real.log (1 / (q * σ)) →
      logMoment D n p f q σ lam ≤
        q ^ 2 * (lam : ℝ) * ((lam : ℝ) + 1) / ((1 - q) * σ ^ 2) +
          C * (q ^ 3 * (lam : ℝ) ^ 3 / σ ^ 3)

end Audit.A3221s3
