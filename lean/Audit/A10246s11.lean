import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s11

structure MDP (S A : Type) [Fintype S] [Fintype A] where
  reward : S → A → S → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, (∑ s' : S, trans s a s') = 1
  start : S → ℝ
  start_nonneg : ∀ s, 0 ≤ start s
  start_sum : (∑ s : S, start s) = 1

structure Policy (S A : Type) [Fintype A] where
  prob : S → A → ℝ
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  prob_sum : ∀ s, (∑ a : A, prob s a) = 1

def nextDist {S A : Type} [Fintype S] [Fintype A]
    (M : MDP S A) (π : Policy S A) (v : S → ℝ) : S → ℝ :=
  fun s' => ∑ s : S, v s * ∑ a : A, π.prob s a * M.trans s a s'

def stateDistAfter {S A : Type} [Fintype S] [Fintype A]
    (M : MDP S A) (π : Policy S A) : ℕ → S → ℝ
  | 0 => M.start
  | n + 1 => nextDist M π (stateDistAfter M π n)

def stateDistFrom {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (π : Policy S A) (s0 : S) : ℕ → S → ℝ
  | 0 => fun s => if s = s0 then 1 else 0
  | n + 1 => nextDist M π (stateDistFrom M π s0 n)

def stageReward {S A : Type} [Fintype S] [Fintype A]
    (M : MDP S A) (π : Policy S A) (v : S → ℝ) : ℝ :=
  ∑ s : S, v s * ∑ a : A, π.prob s a *
    ∑ s' : S, M.trans s a s' * M.reward s a s'

noncomputable def J {S A : Type} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : ℝ) (π : Policy S A) : ℝ :=
  ∑' t : ℕ, γ ^ t * stageReward M π (stateDistAfter M π t)

noncomputable def dpi {S A : Type} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : ℝ) (π : Policy S A) (s : S) : ℝ :=
  (1 - γ) * ∑' t : ℕ, γ ^ t * stateDistAfter M π t s

noncomputable def V {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (γ : ℝ) (π : Policy S A) (s : S) : ℝ :=
  ∑' t : ℕ, γ ^ t * stageReward M π (stateDistFrom M π s t)

noncomputable def Q {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (γ : ℝ) (π : Policy S A) (s : S) (a : A) : ℝ :=
  ∑ s' : S, M.trans s a s' * (M.reward s a s' + γ * V M γ π s')

noncomputable def advantage {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (γ : ℝ) (π : Policy S A) (s : S) (a : A) : ℝ :=
  Q M γ π s a - V M γ π s

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
    (M : MDP S A) (γ : ℝ) (π' π : Policy S A),
    0 ≤ γ → γ < 1 →
      J M γ π' - J M γ π =
        (1 / (1 - γ)) *
          ∑ s : S, dpi M γ π' s *
            ∑ a : A, π'.prob s a * advantage M γ π s a

end Audit.A10246s11
