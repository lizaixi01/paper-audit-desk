import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3460s1

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def policyCost {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
    (C : S → A → ℝ) (pi : ProbabilityTheory.Kernel S A) (s : S) : ℝ :=
  MeasureTheory.integral (pi s) (fun a => C s a)

noncomputable def inducedStateDist {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
    (P : ProbabilityTheory.Kernel (S × A) S) (mu0 : MeasureTheory.Measure S)
    (pi : ProbabilityTheory.Kernel S A) : ℕ → MeasureTheory.Measure S
  | 0 => mu0
  | n + 1 =>
      MeasureTheory.Measure.bind (inducedStateDist P mu0 pi n)
        (fun s => MeasureTheory.Measure.bind (pi s) (fun a => P (s, a)))

noncomputable def stateDistAt {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
    (P : ProbabilityTheory.Kernel (S × A) S) (mu0 : MeasureTheory.Measure S)
    (pi : ProbabilityTheory.Kernel S A) (t : ℕ) : MeasureTheory.Measure S :=
  inducedStateDist P mu0 pi (t - 1)

noncomputable def averageStateDist {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
    (P : ProbabilityTheory.Kernel (S × A) S) (mu0 : MeasureTheory.Measure S)
    (T : ℕ) (pi : ProbabilityTheory.Kernel S A) : MeasureTheory.Measure S :=
  (T : ENNReal)⁻¹ • ∑ t ∈ Finset.Icc 1 T, stateDistAt P mu0 pi t

noncomputable def totalCost {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
    (P : ProbabilityTheory.Kernel (S × A) S) (mu0 : MeasureTheory.Measure S)
    (T : ℕ) (C : S → A → ℝ) (pi : ProbabilityTheory.Kernel S A) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T,
    MeasureTheory.integral (stateDistAt P mu0 pi t)
      (fun s => policyCost C pi s)

noncomputable def zeroOneLoss {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p q : MeasureTheory.Measure A) : ℝ :=
  1 - MeasureTheory.integral p (fun a => (q {a}).toReal)

def isStochasticPolicy {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
    (pi : ProbabilityTheory.Kernel S A) : Prop :=
  ∀ s : S, MeasureTheory.IsProbabilityMeasure (pi s)

def isZeroOneUpperBound {S A : Type} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass A]
    (piStar : ProbabilityTheory.Kernel S A)
    (ell : S → ProbabilityTheory.Kernel S A → ℝ) : Prop :=
  ∀ (s : S) (rho : ProbabilityTheory.Kernel S A),
    isStochasticPolicy rho →
    zeroOneLoss (rho s) (piStar s) ≤ ell s rho

def claim_1 : Prop :=
  ∀ (S A : Type) [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass A],
    ∀ (T : ℕ), 0 < T →
    ∀ (mu0 : MeasureTheory.Measure S),
      MeasureTheory.IsProbabilityMeasure mu0 →
    ∀ (P : ProbabilityTheory.Kernel (S × A) S),
      (∀ p : S × A, MeasureTheory.IsProbabilityMeasure (P p)) →
    ∀ (policyClass : Set (ProbabilityTheory.Kernel S A)),
    ∀ (pi piStar : ProbabilityTheory.Kernel S A),
      isStochasticPolicy pi →
      isStochasticPolicy piStar →
      pi ∈ policyClass →
    ∀ (C : S → A → ℝ),
      (∀ (s : S) (a : A), 0 ≤ C s a ∧ C s a ≤ 1) →
      Measurable (fun p : S × A => C p.1 p.2) →
    ∀ (ell : S → ProbabilityTheory.Kernel S A → ℝ),
      isZeroOneUpperBound piStar ell →
    ∀ (eps : ℝ),
      MeasureTheory.Integrable (fun s : S => ell s pi)
        (averageStateDist P mu0 T piStar) →
      MeasureTheory.integral (averageStateDist P mu0 T piStar)
        (fun s : S => ell s pi) = eps →
      totalCost P mu0 T C pi ≤
        totalCost P mu0 T C piStar + (T : ℝ) ^ 2 * eps

end Audit.A3460s1
