import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s2

open scoped BigOperators

structure FiniteMDP (S A : Type*) [Fintype S] [Fintype A] where
  transition : S → A → S → ℝ
  reward : S → A → S → ℝ
  mu : S → ℝ
  transition_nonneg : ∀ (s : S) (a : A) (s' : S), 0 ≤ transition s a s'
  transition_sum : ∀ (s : S) (a : A), (∑ s' : S, transition s a s') = 1
  mu_nonneg : ∀ (s : S), 0 ≤ mu s
  mu_sum : (∑ s : S, mu s) = 1

structure StationaryPolicy (S A : Type*) [Fintype A] where
  prob : S → A → ℝ
  prob_nonneg : ∀ (s : S) (a : A), 0 ≤ prob s a
  prob_sum : ∀ (s : S), (∑ a : A, prob s a) = 1

noncomputable def expectedNext {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (s : S) (a : A) (f : S → ℝ) : ℝ :=
  ∑ s' : S, M.transition s a s' * f s'

noncomputable def expectedReward {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (s : S) (a : A) : ℝ :=
  ∑ s' : S, M.transition s a s' * M.reward s a s'

noncomputable def policyReward {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : StationaryPolicy S A) (s : S) : ℝ :=
  ∑ a : A, π.prob s a * expectedReward M s a

noncomputable def policyNext {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : StationaryPolicy S A) (f : S → ℝ) (s : S) : ℝ :=
  ∑ a : A, π.prob s a * expectedNext M s a f

noncomputable def rewardIter {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : StationaryPolicy S A) : ℕ → S → ℝ
  | 0 => fun s => policyReward M π s
  | n + 1 => fun s => policyNext M π (rewardIter M π n) s

noncomputable def valueFunction {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (γ : ℝ) (π : StationaryPolicy S A) (s : S) : ℝ :=
  ∑' n : ℕ, γ ^ n * rewardIter M π n s

noncomputable def policyReturn {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (γ : ℝ) (π : StationaryPolicy S A) : ℝ :=
  ∑ s : S, M.mu s * valueFunction M γ π s

noncomputable def actionValue {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (γ : ℝ) (π : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  expectedReward M s a +
    γ * ∑ s' : S, M.transition s a s' * valueFunction M γ π s'

noncomputable def advantage {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (γ : ℝ) (π : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  actionValue M γ π s a - valueFunction M γ π s

noncomputable def stateStep {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : StationaryPolicy S A) (p : S → ℝ) (s' : S) : ℝ :=
  ∑ s : S, p s * (∑ a : A, π.prob s a * M.transition s a s')

noncomputable def stateDistIter {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (π : StationaryPolicy S A) : ℕ → S → ℝ
  | 0 => M.mu
  | n + 1 => fun s' => stateStep M π (stateDistIter M π n) s'

noncomputable def discountedState {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (γ : ℝ) (π : StationaryPolicy S A) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * stateDistIter M π n s

noncomputable def tvDiv {S A : Type*} [Fintype A]
    (π' π : StationaryPolicy S A) (s : S) : ℝ :=
  (1 / 2) * ∑ a : A, |π'.prob s a - π.prob s a|

noncomputable def epsilonAdv {S A : Type*} [Fintype S] [Fintype A]
    (M : FiniteMDP S A) (γ : ℝ)
    (π π' : StationaryPolicy S A) : ℝ :=
  sSup (Set.range (fun s : S =>
    |∑ a : A, π'.prob s a * advantage M γ π s a|))

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A],
  ∀ (M : FiniteMDP S A) (γ : ℝ),
    0 ≤ γ → γ < 1 →
    ∀ (π' π : StationaryPolicy S A),
      let eps : ℝ := epsilonAdv M γ π π';
      policyReturn M γ π' - policyReturn M γ π ≥
        (1 / (1 - γ)) *
          ∑ s : S, discountedState M γ π s *
            (∑ a : A, π'.prob s a *
              (advantage M γ π s a -
                (2 * γ * eps) / (1 - γ) * tvDiv π' π s))

end Audit.A10246s2
