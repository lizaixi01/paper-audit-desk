import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s13

def Policy (S A : Type*) [MeasurableSpace A] : Type _ :=
  S → MeasureTheory.ProbabilityMeasure A

structure MDP (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  R : S → A → S → ℝ
  P : S → A → MeasureTheory.ProbabilityMeasure S
  μ : MeasureTheory.ProbabilityMeasure S

noncomputable def stateDist {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (m : MDP S A) (π : Policy S A) (t : ℕ) : MeasureTheory.Measure S :=
  Nat.rec (motive := fun _ => MeasureTheory.Measure S)
    (m.μ : MeasureTheory.Measure S)
    (fun _ prev =>
      MeasureTheory.Measure.bind prev
        (fun s =>
          MeasureTheory.Measure.bind
            ((π s : MeasureTheory.ProbabilityMeasure A) : MeasureTheory.Measure A)
            (fun a =>
              ((m.P s a : MeasureTheory.ProbabilityMeasure S) :
                MeasureTheory.Measure S))))
    t

noncomputable def expectedRewardAt {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (m : MDP S A) (π : Policy S A) (t : ℕ) : ℝ :=
  ∫ s : S,
    (∫ a : A,
      (∫ s' : S, m.R s a s' ∂
        ((m.P s a : MeasureTheory.ProbabilityMeasure S) :
          MeasureTheory.Measure S))
      ∂ ((π s : MeasureTheory.ProbabilityMeasure A) :
          MeasureTheory.Measure A))
    ∂ stateDist m π t

noncomputable def J {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (m : MDP S A) (γ : ℝ) (π : Policy S A) : ℝ :=
  ∑' t : ℕ, γ ^ t * expectedRewardAt m π t

def EuclideanFeasible {S A Θ : Type*} [MeasurableSpace A]
    [NormedAddCommGroup Θ]
    (πOf : Θ → Policy S A) (θk : Θ) (δ : ℝ) (π : Policy S A) : Prop :=
  ∃ θ : Θ, πOf θ = π ∧ ‖θ - θk‖ ≤ δ

def IsEuclideanLocalUpdate {S A Θ : Type*} [MeasurableSpace S]
    [MeasurableSpace A] [NormedAddCommGroup Θ]
    (m : MDP S A) (γ : ℝ) (πOf : Θ → Policy S A) (θk : Θ) (δ : ℝ)
    (πnext : Policy S A) : Prop :=
  EuclideanFeasible πOf θk δ πnext ∧
    ∀ π : Policy S A,
      EuclideanFeasible πOf θk δ π → J m γ π ≤ J m γ πnext

def claim_1 : Prop :=
  ∀ {S A Θ : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ],
    ∀ (m : MDP S A) (γ : ℝ),
      0 ≤ γ → γ < 1 →
      ∀ (πOf : Θ → Policy S A) (θk : Θ) (πk : Policy S A) (δ : ℝ),
        0 < δ → πk = πOf θk →
        ∃ πnext : Policy S A,
          IsEuclideanLocalUpdate m γ πOf θk δ πnext

end Audit.A10246s13
