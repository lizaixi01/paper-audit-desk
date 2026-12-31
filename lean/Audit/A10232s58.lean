import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s58

open MeasureTheory ProbabilityTheory

noncomputable def BigOAtTop (f g : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |f n| ≤ C * |g n|

noncomputable def SameOrder (f g : ℕ → ℝ) : Prop :=
  BigOAtTop f g ∧ BigOAtTop g f

noncomputable def gaussianNoiseLaw (n : ℕ) (σ : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (Real.toNNReal (σ ^ 2)))

noncomputable def HasGaussianNoise {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (σ : ℝ)
    (μ : Measure Ω) (z : Ω → Fin n → ℝ) : Prop :=
  Measure.map z μ = gaussianNoiseLaw n σ

noncomputable def l1Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin p => |v i|)

noncomputable def l0Norm {p : ℕ} (v : Fin p → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin p => if v i = 0 then (0 : ℝ) else 1)

noncomputable def squaredResidual {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (v : Fin p → ℝ) : ℝ :=
  Finset.univ.sum (fun i : Fin n => (y i - (X.mulVec v) i) ^ 2)

noncomputable def IsFeasible {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (v : Fin p → ℝ) (τ : ℝ) : Prop :=
  ∀ j : Fin p,
    |(X.transpose.mulVec (y - X.mulVec v)) j| ≤ τ

noncomputable def IsDantzigSelector {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (v : Fin p → ℝ) (τ : ℝ) : Prop :=
  IsFeasible X y v τ ∧
    ∀ w : Fin p → ℝ, IsFeasible X y w τ → l1Norm v ≤ l1Norm w

noncomputable def IsL0PenalizedSelector {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (v : Fin p → ℝ) (Λ σ : ℝ) : Prop :=
  ∀ w : Fin p → ℝ,
    squaredResidual X y v + Λ * σ ^ 2 * l0Norm v ≤
      squaredResidual X y w + Λ * σ ^ 2 * l0Norm w

noncomputable def softThreshold (δ t : ℝ) : ℝ :=
  if |t| ≤ δ then 0
  else if 0 < t then t - δ
  else t + δ

noncomputable def hardThreshold (δ t : ℝ) : ℝ :=
  if |t| ≤ δ then 0
  else t

noncomputable def softThresholdVector {p : ℕ} (δ : ℝ) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i => softThreshold δ (v i)

noncomputable def hardThresholdVector {p : ℕ} (δ : ℝ) (v : Fin p → ℝ) : Fin p → ℝ :=
  fun i => hardThreshold δ (v i)

noncomputable def claim_1 : Prop :=
  ∀ (lam ricLevel : ℕ → ℝ),
    (∀ p : ℕ, 2 ≤ p → 0 < lam p) →
    (∀ p : ℕ, 2 ≤ p → 0 < ricLevel p) →
    SameOrder lam (fun p : ℕ => Real.sqrt (2 * Real.log (p : ℝ))) →
    SameOrder ricLevel (fun p : ℕ => Real.sqrt (2 * Real.log (p : ℝ))) →
    SameOrder lam ricLevel →
    ∀ (n p : ℕ), 2 ≤ p → p = n →
    ∀ (σ : ℝ), 0 ≤ σ →
    ∀ (X : Matrix (Fin n) (Fin p) ℝ),
      X.transpose * X = (1 : Matrix (Fin p) (Fin p) ℝ) →
    ∀ (β : Fin p → ℝ),
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω),
      IsProbabilityMeasure μ →
    ∀ (z : Ω → Fin n → ℝ),
      HasGaussianNoise n σ μ z →
    ∀ ω : Ω,
      let y : Fin n → ℝ := X.mulVec β + z ω
      (∀ v : Fin p → ℝ,
          IsDantzigSelector X y v (lam p * σ) ↔
            v = softThresholdVector (lam p * σ) (X.transpose.mulVec y)) ∧
      IsL0PenalizedSelector X y
        (hardThresholdVector (ricLevel p * σ) (X.transpose.mulVec y))
        ((ricLevel p) ^ 2) σ ∧
      (IsFeasible X y β (lam p * σ) ↔
        ∀ j : Fin p, |(X.transpose.mulVec (z ω)) j| ≤ lam p * σ)

end Audit.A10232s58
