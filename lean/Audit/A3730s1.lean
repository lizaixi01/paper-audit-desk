import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3730s1

noncomputable def Policy (S A : Type) := S → A → ℝ

noncomputable def QFunction (S A : Type) := S → A → ℝ

structure MDP (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  transition : S → A → S → ℝ
  gamma : ℝ
  rewardMax : ℝ
  reward_bound : ∀ s a, |reward s a| ≤ rewardMax
  rewardMax_nonneg : 0 ≤ rewardMax
  gamma_range : 0 < gamma ∧ gamma < 1

def PolicyValid {S A : Type} [Fintype A] (p : Policy S A) : Prop :=
  (∀ s a, 0 ≤ p s a) ∧ ∀ s, ∑ a, p s a = 1

def TransitionValid {S A : Type} [Fintype S] [Fintype A]
    (m : MDP S A) : Prop :=
  (∀ s a s', 0 ≤ m.transition s a s') ∧
    ∀ s a, ∑ s', m.transition s a s' = 1

noncomputable def ActionExpectation {S A : Type} [Fintype A]
    (p : Policy S A) (q : QFunction S A) (s : S) : ℝ :=
  ∑ a, p s a * q s a

noncomputable def Bellman {S A : Type} [Fintype S] [Fintype A]
    (m : MDP S A) (p : Policy S A) (q : QFunction S A) : QFunction S A :=
  fun s a =>
    m.reward s a +
      m.gamma * ∑ s', m.transition s a s' *
        ∑ a', p s' a' * q s' a'

noncomputable def CQLUpdate {S A : Type} [Fintype S] [Fintype A]
    (m : MDP S A) (p : Policy S A) (q : QFunction S A)
    (mu : Policy S A) (behavior : Policy S A)
    (alpha : ℝ) : QFunction S A :=
  fun s a =>
    Bellman m p q s a -
      alpha * ((mu s a - behavior s a) / behavior s a)

noncomputable def ExpectedQGap {S A : Type} [Fintype A]
    (behavior : Policy S A) (mu : Policy S A)
    (qHat : QFunction S A) (q : QFunction S A) (s : S) : ℝ :=
  ActionExpectation behavior qHat s - ActionExpectation mu qHat s -
    (ActionExpectation behavior q s - ActionExpectation mu q s)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (m : MDP S A)
    (policy : Nat → Policy S A)
    (behavior : Policy S A)
    (mu : Nat → Policy S A)
    (q : Nat → QFunction S A),
    PolicyValid behavior ∧
    TransitionValid m ∧
    (∀ k, PolicyValid (policy k)) ∧
    (∀ k, PolicyValid (mu k)) ∧
    (∀ s a, 0 < behavior s a) ∧
    (∀ k, q (k + 1) = Bellman m (policy k) (q k)) →
    ∃ (alpha : Nat → ℝ) (qHat : Nat → QFunction S A),
      (∀ k, 0 < alpha k) ∧
      (∀ k, qHat (k + 1) =
        CQLUpdate m (policy k) (qHat k) (mu k) behavior (alpha k)) ∧
      (∀ k, ∀ s, ExpectedQGap behavior (mu k) (qHat k) (q k) s > 0)

end Audit.A3730s1
