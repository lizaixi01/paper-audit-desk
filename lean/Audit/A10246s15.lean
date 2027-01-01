import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s15

noncomputable def IsPolicy {S A : Type} [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a : A, π s a = 1)

noncomputable def IsKernel {S A : Type} [Fintype S] (P : S → A → S → ℝ) : Prop :=
  (∀ s a s', 0 ≤ P s a s') ∧ (∀ s a, ∑ s' : S, P s a s' = 1)

noncomputable def IsInitial {S : Type} [Fintype S] (μ : S → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ (∑ s : S, μ s = 1)

noncomputable def prob_step {S A : Type} [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (s s' : S) : ℝ :=
  ∑ a : A, π s a * P s a s'

noncomputable def state_prob_from {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (s0 : S) : ℕ → S → ℝ
  | 0, s => if s = s0 then (1 : ℝ) else 0
  | Nat.succ n, s' => ∑ s : S, state_prob_from P π s0 n s * prob_step P π s s'

noncomputable def state_prob_init {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) : ℕ → S → ℝ
  | 0, s => μ s
  | Nat.succ n, s' => ∑ s : S, state_prob_init P π μ n s * prob_step P π s s'

noncomputable def expected_reward_from {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (π : S → A → ℝ)
    (s0 : S) (n : ℕ) : ℝ :=
  ∑ s : S, state_prob_from P π s0 n s *
    (∑ a : A, π s a * ∑ s' : S, P s a s' * R s a s')

noncomputable def value {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (s0 : S) : ℝ :=
  ∑' n : ℕ, γ ^ n * expected_reward_from P R π s0 n

noncomputable def action_value {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s' : S, P s a s' * (R s a s' + γ * value P R γ π s')

noncomputable def advantage {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (s : S) (a : A) : ℝ :=
  action_value P R γ π s a - value P R γ π s

noncomputable def discounted_state_distribution {S A : Type}
    [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (γ : ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * state_prob_init P π μ n s

noncomputable def performance {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (μ : S → ℝ) (P : S → A → S → ℝ) (R : S → A → S → ℝ)
    (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  ∑ s : S, μ s * value P R γ π s

noncomputable def total_variation {S A : Type} [Fintype A]
    (π π' : S → A → ℝ) (s : S) : ℝ :=
  (1 / 2) * ∑ a : A, |π' s a - π s a|

noncomputable def state_max {S : Type} (f : S → ℝ) : ℝ :=
  sSup (Set.range f)

noncomputable def expected_advantage {S A : Type}
    [Fintype S] [Fintype A] [DecidableEq S]
    (μ : S → ℝ) (P : S → A → S → ℝ) (R : S → A → S → ℝ)
    (γ : ℝ) (π π' : S → A → ℝ) : ℝ :=
  ∑ s : S, discounted_state_distribution P π μ γ s *
    ∑ a : A, π' s a * advantage P R γ π s a

noncomputable def epsilon_adv {S A : Type}
    [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (γ : ℝ)
    (π π' : S → A → ℝ) : ℝ :=
  state_max (fun s : S => |∑ a : A, π' s a * advantage P R γ π s a|)

noncomputable def max_tv {S A : Type} [Fintype A]
    (π π' : S → A → ℝ) : ℝ :=
  state_max (fun s : S => total_variation π π' s)

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    (γ : ℝ) (μ : S → ℝ) (R : S → A → S → ℝ)
    (P : S → A → S → ℝ) (π π' : S → A → ℝ),
    0 ≤ γ → γ < 1 → IsInitial μ → IsKernel P →
    IsPolicy π → IsPolicy π' →
    (performance μ P R γ π' - performance μ P R γ π ≥
      (1 / (1 - γ)) * expected_advantage μ P R γ π π' -
        (2 * γ * epsilon_adv P R γ π π' / ((1 - γ) ^ 2)) *
          max_tv π' π ∧
     performance μ P R γ π' - performance μ P R γ π ≤
      (1 / (1 - γ)) * expected_advantage μ P R γ π π' +
        (2 * γ * epsilon_adv P R γ π π' / ((1 - γ) ^ 2)) *
          max_tv π' π)

end Audit.A10246s15
