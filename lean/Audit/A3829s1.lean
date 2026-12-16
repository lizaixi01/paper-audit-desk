import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s1

structure CQLMDP (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → ℝ
  transition : S → A → S → ℝ
  transition_nonneg : ∀ s a s', 0 ≤ transition s a s'
  transition_sum : ∀ s a, ∑ s', transition s a s' = 1
  gamma : ℝ
  gamma_pos : 0 < gamma
  gamma_lt_one : gamma < 1
  behavior : S → PMF A
  reward_bound : ℝ
  reward_bounded : ∀ s a, |reward s a| ≤ reward_bound

def expectation {S A : Type} [Fintype S] [Fintype A]
    (p : S → PMF A) (f : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, ((p s a).toReal) * f s a

def bellman {S A : Type} [Fintype S] [Fintype A]
    (M : CQLMDP S A) (policy : S → PMF A) (q : S → A → ℝ) : S → A → ℝ :=
  fun s a => M.reward s a + M.gamma *
    ∑ s', M.transition s a s' * expectation policy q s'

def trueIterates {S A : Type} [Fintype S] [Fintype A]
    (M : CQLMDP S A) (policy : ℕ → S → PMF A) : ℕ → S → A → ℝ
  | 0 => fun _ _ => 0
  | k + 1 => bellman M (policy k) (trueIterates M policy k)

def cqlIterates {S A : Type} [Fintype S] [Fintype A]
    (M : CQLMDP S A) (policy : ℕ → S → PMF A)
    (mu : ℕ → S → PMF A) (alpha : ℕ → ℝ) : ℕ → S → A → ℝ
  | 0 => fun _ _ => 0
  | k + 1 => fun s a => bellman M (policy k) (cqlIterates M policy mu alpha k) s a -
      alpha k * (((mu k s a).toReal) - ((M.behavior s a).toReal))

def gap {S A : Type} [Fintype S] [Fintype A]
    (p q : S → PMF A) (f : S → A → ℝ) (s : S) : ℝ :=
  expectation p f s - expectation q f s

def claim_1 {S A : Type} [Fintype S] [Fintype A] : Prop :=
  ∀ (M : CQLMDP S A) (policy muSequence : ℕ → S → PMF A),
    ∃ alpha : ℕ → ℝ, ∀ k s,
      gap M.behavior (muSequence k)
        (cqlIterates M policy muSequence alpha (k + 1)) s >
      gap M.behavior (muSequence k)
        (trueIterates M policy (k + 1)) s

end Audit.A3829s1
