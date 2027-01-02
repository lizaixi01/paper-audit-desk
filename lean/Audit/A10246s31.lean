import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s31

structure MDP (S A : Type) [Fintype S] [Fintype A] where
  R : S → A → S → ℝ
  P : S → A → S → ℝ
  mu : S → ℝ
  gamma : ℝ
  P_nonneg : ∀ s a s', 0 ≤ P s a s'
  P_sum_one : ∀ s a, ∑ s' : S, P s a s' = 1
  mu_nonneg : ∀ s, 0 ≤ mu s
  mu_sum_one : ∑ s : S, mu s = 1
  gamma_nonneg : 0 ≤ gamma
  gamma_lt_one : gamma < 1

structure StationaryPolicy (S A : Type) [Fintype A] where
  prob : S → A → ℝ
  nonneg : ∀ s a, 0 ≤ prob s a
  sum_one : ∀ s, ∑ a : A, prob s a = 1

noncomputable def stateProb {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (mu : S → ℝ) (pi : StationaryPolicy S A) : ℕ → S → ℝ
  | 0, s => mu s
  | t + 1, s' => ∑ s : S, ∑ a : A, stateProb P mu pi t s * pi.prob s a * P s a s'

noncomputable def discountedStateDist {S A : Type} [Fintype S] [Fintype A]
    (mdp : MDP S A) (pi : StationaryPolicy S A) (s : S) : ℝ :=
  (1 - mdp.gamma) * ∑' t : ℕ, mdp.gamma ^ t * stateProb mdp.P mdp.mu pi t s

noncomputable def deltaFn {S A : Type} (gamma : ℝ) (R : S → A → S → ℝ)
    (f : S → ℝ) (s : S) (a : A) (s' : S) : ℝ :=
  R s a s' + gamma * f s' - f s

noncomputable def deltaBar {S A : Type} [Fintype S] [Fintype A]
    (mdp : MDP S A) (f : S → ℝ) (pi' : StationaryPolicy S A) (s : S) : ℝ :=
  ∑ a : A, pi'.prob s a * ∑ s' : S, mdp.P s a s' * deltaFn mdp.gamma mdp.R f s a s'

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (mdp : MDP S A) (f : S → ℝ) (pi' pi : StationaryPolicy S A),
    let lhs := dotProduct (discountedStateDist mdp pi) (deltaBar mdp f pi')
    let mid := ∑ s : S, discountedStateDist mdp pi s *
      ∑ a : A, pi'.prob s a * ∑ s' : S, mdp.P s a s' * deltaFn mdp.gamma mdp.R f s a s'
    let rhs := ∑ s : S, discountedStateDist mdp pi s *
      ∑ a : A, pi.prob s a * ∑ s' : S, mdp.P s a s' *
        ((pi'.prob s a / pi.prob s a) * deltaFn mdp.gamma mdp.R f s a s')
    lhs = mid ∧ mid = rhs

end Audit.A10246s31
