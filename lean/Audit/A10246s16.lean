import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s16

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

noncomputable def dKLPolicy {S A : Type} [Fintype A]
    (pi' pi : StationaryPolicy S A) (s : S) : ℝ :=
  ∑ a : A, pi'.prob s a * Real.log (pi'.prob s a / pi.prob s a)

noncomputable def dKLBar {S A : Type} [Fintype S] [Fintype A]
    (mdp : MDP S A) (pi' pi : StationaryPolicy S A) : ℝ :=
  ∑ s : S, discountedStateDist mdp pi s * dKLPolicy pi' pi s

noncomputable def ancestorObj {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : MDP S A) (alpha : ℝ) (pi_k pi : StationaryPolicy S A) : ℝ :=
  (∑ s : S, discountedStateDist mdp pi_k s *
    ∑ a : A, pi.prob s a * advantageFn mdp.P mdp.gamma mdp.R pi_k s a) -
  alpha * Real.sqrt (dKLBar mdp pi pi_k)

def ancestorFeasible {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (mdp : MDP S A) {m : ℕ} (C : Fin m → S → A → S → ℝ) (d : Fin m → ℝ)
    (beta : Fin m → ℝ) (PiTheta : Set (StationaryPolicy S A))
    (pi_k : StationaryPolicy S A) : Set (StationaryPolicy S A) :=
  {pi | pi ∈ PiTheta ∧
    ∀ i : Fin m,
      expectedReturn mdp.P mdp.mu mdp.gamma (C i) pi_k +
        (∑ s : S, discountedStateDist mdp pi_k s *
          ∑ a : A, pi.prob s a * (advantageFn mdp.P mdp.gamma (C i) pi_k s a / (1 - mdp.gamma))) +
        beta i * Real.sqrt (dKLBar mdp pi pi_k) ≤ d i}

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (mdp : MDP S A) (m : ℕ) (C : Fin m → S → A → S → ℝ) (d : Fin m → ℝ)
    (PiTheta : Set (StationaryPolicy S A)),
    ∃ (alpha : ℕ → ℝ) (beta : ℕ → Fin m → ℝ),
      ∀ (k : ℕ) (pi_k : StationaryPolicy S A),
        pi_k ∈ PiTheta →
        (∀ i : Fin m, expectedReturn mdp.P mdp.mu mdp.gamma (C i) pi_k ≤ d i) →
        let feas := ancestorFeasible mdp C d (beta k) PiTheta pi_k
        feas.Nonempty ∧
        ∀ pi_next ∈ feas,
          (∀ pi ∈ feas, ancestorObj mdp (alpha k) pi_k pi ≤ ancestorObj mdp (alpha k) pi_k pi_next) →
          expectedReturn mdp.P mdp.mu mdp.gamma mdp.R pi_k ≤
            expectedReturn mdp.P mdp.mu mdp.gamma mdp.R pi_next ∧
          (∀ i : Fin m, expectedReturn mdp.P mdp.mu mdp.gamma (C i) pi_next ≤ d i)

end Audit.A10246s16
