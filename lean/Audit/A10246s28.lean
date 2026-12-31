import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s28

open scoped BigOperators

structure MarkovDecisionProcess (S A : Type) where
  reward : S → A → S → ℝ
  transition : S → A → S → ℝ
  mu : S → ℝ
  gamma : ℝ

def IsInitialDistribution (S : Type) [Fintype S] (mu : S → ℝ) : Prop :=
  (∀ s, 0 ≤ mu s) ∧ (∀ s, mu s ≤ 1) ∧ (∑ s, mu s = 1)

def IsTransitionProbability (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) : Prop :=
  (∀ s a s', 0 ≤ P s a s') ∧ (∀ s a s', P s a s' ≤ 1) ∧
    (∀ s a, ∑ s', P s a s' = 1)

def IsStationaryPolicy (S A : Type) [Fintype A]
    (pi : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ pi s a) ∧ (∀ s a, pi s a ≤ 1) ∧
    (∀ s, ∑ a, pi s a = 1)

noncomputable def stateDist (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (pi : S → A → ℝ) (mu : S → ℝ) :
    ℕ → S → ℝ
  | 0 => mu
  | n + 1 => fun s' =>
      ∑ s, stateDist S A P pi mu n s *
        ∑ a, pi s a * P s a s'

noncomputable def expectedReward (S A : Type) [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ)
    (pi : S → A → ℝ) (mu : S → ℝ) (n : ℕ) : ℝ :=
  ∑ s, stateDist S A P pi mu n s *
    ∑ a, pi s a * ∑ s', P s a s' * R s a s'

noncomputable def discountedReturn (S A : Type) [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ)
    (mu : S → ℝ) (gamma : ℝ) (pi : S → A → ℝ) : ℝ :=
  ∑' n, gamma ^ n * expectedReward S A R P pi mu n

noncomputable def initialPotential (S : Type) [Fintype S]
    (mu : S → ℝ) (f : S → ℝ) : ℝ :=
  ∑ s, mu s * f s

noncomputable def minusShapedReward (S A : Type) (gamma : ℝ)
    (f : S → ℝ) (R : S → A → S → ℝ) : S → A → S → ℝ :=
  fun s a s' => R s a s' + gamma * f s' - f s

noncomputable def plusShapedReward (S A : Type) (gamma : ℝ)
    (f : S → ℝ) (R : S → A → S → ℝ) : S → A → S → ℝ :=
  fun s a s' => R s a s' + gamma * f s' + f s

def MaximizesDiscountedReturn (S A : Type) [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ)
    (mu : S → ℝ) (gamma : ℝ) (pi : S → A → ℝ) : Prop :=
  IsStationaryPolicy S A pi ∧
    ∀ pi' : S → A → ℝ,
      IsStationaryPolicy S A pi' →
        discountedReturn S A R P mu gamma pi' ≤
          discountedReturn S A R P mu gamma pi

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (mdp : MarkovDecisionProcess S A),
    IsInitialDistribution S mdp.mu →
    IsTransitionProbability S A mdp.transition →
    (0 ≤ mdp.gamma ∧ mdp.gamma < 1) →
    ∀ f : S → ℝ,
      (∀ pi : S → A → ℝ,
        IsStationaryPolicy S A pi →
          discountedReturn S A mdp.reward mdp.transition mdp.mu mdp.gamma pi =
            initialPotential S mdp.mu f +
              discountedReturn S A
                (minusShapedReward S A mdp.gamma f mdp.reward)
                mdp.transition mdp.mu mdp.gamma pi) ∧
      (∀ (pi pi' : S → A → ℝ),
        IsStationaryPolicy S A pi →
        IsStationaryPolicy S A pi' →
          discountedReturn S A mdp.reward mdp.transition mdp.mu mdp.gamma pi -
            discountedReturn S A mdp.reward mdp.transition mdp.mu mdp.gamma pi' =
          discountedReturn S A
              (minusShapedReward S A mdp.gamma f mdp.reward)
              mdp.transition mdp.mu mdp.gamma pi -
            discountedReturn S A
              (minusShapedReward S A mdp.gamma f mdp.reward)
              mdp.transition mdp.mu mdp.gamma pi') ∧
      (∀ pi : S → A → ℝ,
        IsStationaryPolicy S A pi →
          (MaximizesDiscountedReturn S A mdp.reward mdp.transition mdp.mu mdp.gamma pi ↔
            MaximizesDiscountedReturn S A
              (plusShapedReward S A mdp.gamma f mdp.reward)
              mdp.transition mdp.mu mdp.gamma pi))

end Audit.A10246s28
