import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s3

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

noncomputable def expectedReturn {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (mu : S → ℝ) (gamma : ℝ)
    (cost : S → A → S → ℝ) (pi : StationaryPolicy S A) : ℝ :=
  ∑' t : ℕ, gamma ^ t * ∑ s : S, ∑ a : A, ∑ s' : S,
    stateProb P mu pi t s * pi.prob s a * P s a s' * cost s a s'

noncomputable def valueFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (gamma : ℝ) (cost : S → A → S → ℝ)
    (pi : StationaryPolicy S A) (s : S) : ℝ :=
  expectedReturn P (fun x => if x = s then 1 else 0) gamma cost pi

noncomputable def actionValueFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (gamma : ℝ) (cost : S → A → S → ℝ)
    (pi : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  ∑ s' : S, P s a s' * (cost s a s' + gamma * valueFn P gamma cost pi s')

noncomputable def advantageFn {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (gamma : ℝ) (cost : S → A → S → ℝ)
    (pi : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  actionValueFn P gamma cost pi s a - valueFn P gamma cost pi s

noncomputable def dTVPolicy {S A : Type} [Fintype A]
    (pi' pi : StationaryPolicy S A) (s : S) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : A, |pi'.prob s a - pi.prob s a|

noncomputable def epsCost {S A : Type} [Fintype S] [Fintype A] [Nonempty S] [DecidableEq S]
    (mdp : MDP S A) (cost : S → A → S → ℝ)
    (pi' pi : StationaryPolicy S A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s : S => |∑ a : A, pi'.prob s a * advantageFn mdp.P mdp.gamma cost pi s a|)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (mdp : MDP S A) (pi' pi : StationaryPolicy S A) (C : S → A → S → ℝ),
    let eps := epsCost mdp C pi' pi
    expectedReturn mdp.P mdp.mu mdp.gamma C pi' -
      expectedReturn mdp.P mdp.mu mdp.gamma C pi ≤
      (1 / (1 - mdp.gamma)) *
        ∑ s : S, discountedStateDist mdp pi s *
          ∑ a : A, pi'.prob s a *
            (advantageFn mdp.P mdp.gamma C pi s a +
              (2 * mdp.gamma * eps / (1 - mdp.gamma)) * dTVPolicy pi' pi s)

end Audit.A10246s3
