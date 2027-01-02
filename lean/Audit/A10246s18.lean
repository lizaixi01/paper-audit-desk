import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s18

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

noncomputable def dKLPolicy {S A : Type} [Fintype A]
    (pi' pi : StationaryPolicy S A) (s : S) : ℝ :=
  ∑ a : A, pi'.prob s a * Real.log (pi'.prob s a / pi.prob s a)

noncomputable def dKLBar {S A : Type} [Fintype S] [Fintype A]
    (mdp : MDP S A) (pi' pi : StationaryPolicy S A) : ℝ :=
  ∑ s : S, discountedStateDist mdp pi s * dKLPolicy pi' pi s

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (mdp : MDP S A) (p : ℕ)
    (piParam : EuclideanSpace ℝ (Fin p) → StationaryPolicy S A)
    (theta_k theta : EuclideanSpace ℝ (Fin p)),
    piParam theta_k = piParam theta →
    (∀ s : S, ∀ a : A, DifferentiableAt ℝ (fun t => (piParam t).prob s a) theta) →
    let f := fun t => dKLBar mdp (piParam t) (piParam theta_k)
    f theta = 0 ∧ HasGradientAt f 0 theta

end Audit.A10246s18
