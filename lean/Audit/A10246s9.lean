import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s9

structure MDP (S A : Type*) [Fintype S] where
  R : S × A × S → ℝ
  P : S × A × S → ℝ
  P_nonneg : ∀ s a s', 0 ≤ P (s, a, s')
  P_le_one : ∀ s a s', P (s, a, s') ≤ 1
  P_sum_eq_one : ∀ s a, ∑ s' : S, P (s, a, s') = 1
  mu : S → ℝ
  mu_nonneg : ∀ s, 0 ≤ mu s
  mu_le_one : ∀ s, mu s ≤ 1
  mu_sum_eq_one : ∑ s : S, mu s = 1

structure Policy (S A : Type*) [Fintype A] where
  prob : S → A → ℝ
  nonneg : ∀ s a, 0 ≤ prob s a
  le_one : ∀ s a, prob s a ≤ 1
  sum_eq_one : ∀ s, ∑ a : A, prob s a = 1

noncomputable def stateKernel {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (pi : Policy S A) (s' s : S) : ℝ :=
  ∑ a : A, M.P (s, a, s') * pi.prob s a

noncomputable def stateVisitProb {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (pi : Policy S A) : ℕ → S → ℝ
  | 0 => M.mu
  | t + 1 => fun s' => ∑ s : S, stateKernel M pi s' s * stateVisitProb M pi t s

noncomputable def discountedStateDist {S A : Type*} [Fintype S] [Fintype A]
    (M : MDP S A) (γ : ℝ) (pi : Policy S A) (s : S) : ℝ :=
  (1 - γ) * (∑' t : ℕ, γ ^ t * stateVisitProb M pi t s)

noncomputable def policyTV {S A : Type*} [Fintype A]
    (pi' pi : Policy S A) (s : S) : ℝ :=
  (1 / 2 : ℝ) * (∑ a : A, |pi'.prob s a - pi.prob s a|)

noncomputable def l1Norm {S : Type*} [Fintype S] (v : S → ℝ) : ℝ :=
  ∑ s : S, |v s|

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] (M : MDP S A) (γ : ℝ),
    0 ≤ γ → γ < 1 →
    ∀ (pi pi' : Policy S A),
      l1Norm (fun s => discountedStateDist M γ pi' s - discountedStateDist M γ pi s) ≤
        (2 * γ / (1 - γ)) * (∑ s : S, discountedStateDist M γ pi s * policyTV pi' pi s)

end Audit.A10246s9
