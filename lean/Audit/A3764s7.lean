import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3764s7

structure MDP (S A : Type) where
  reward : S → A → ℝ
  transition : S → A → S → ℝ
  initial : S → ℝ
  discount : ℝ

structure Sample (S A : Type) where
  state : S
  action : A
  reward : ℝ
  nextState : S

def Pol (S A : Type) : Type := S → A → ℝ

noncomputable def polTrans {S A : Type} [Fintype A] (mdp : MDP S A) (policy : Pol S A) : S → S → ℝ :=
  fun s t => ∑ a, policy s a * mdp.transition s a t

noncomputable def probStep {S A : Type} [Fintype S] [Fintype A] (mdp : MDP S A) (policy : Pol S A) : (S → ℝ) → S → ℝ :=
  fun v t => ∑ s, v s * polTrans mdp policy s t

noncomputable def discountedOccupancy {S A : Type} [Fintype S] [Fintype A]
    (mdp : MDP S A) (policy : Pol S A) : S → ℝ :=
  fun t =>
    ∑' n : ℕ, (1 - mdp.discount) * mdp.discount ^ n *
      ((probStep mdp policy)^[n] mdp.initial) t

noncomputable def discountedReturn {S A : Type} [Fintype S] [Fintype A]
    (mdp : MDP S A) (policy : Pol S A) : ℝ :=
  ∑ s, discountedOccupancy mdp policy s *
    ∑ a, policy s a * mdp.reward s a

def stateCount {S A : Type} [DecidableEq S]
    (samples : List (Sample S A)) (s : S) : ℕ :=
  (samples.filter fun sample => sample.state = s).length

def stateActionCount {S A : Type} [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) (s : S) (a : A) : ℕ :=
  (samples.filter fun sample => sample.state = s ∧ sample.action = a).length

noncomputable def empiricalBehavior {S A : Type} [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) : Pol S A :=
  fun s a =>
    if stateCount samples s = 0 then 0 else
      (stateActionCount samples s a : ℝ) / (stateCount samples s : ℝ)

noncomputable def empiricalReward {S A : Type} [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) : S → A → ℝ :=
  fun s a =>
    let matching := samples.filter fun sample => sample.state = s ∧ sample.action = a
    if matching.isEmpty then 0 else
      (matching.map fun sample => sample.reward).sum / (matching.length : ℝ)

noncomputable def empiricalTransition {S A : Type} [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) : S → A → S → ℝ :=
  fun s a t =>
    let matching := samples.filter fun sample => sample.state = s ∧ sample.action = a
    let observations := matching.filter fun sample => sample.nextState = t
    if matching.isEmpty then 0 else
      (observations.length : ℝ) / (matching.length : ℝ)

noncomputable def empiricalMDP {S A : Type} [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) (actual : MDP S A) : MDP S A where
  reward := empiricalReward samples
  transition := empiricalTransition samples
  initial := actual.initial
  discount := actual.discount

noncomputable def cqlDivergence {S A : Type} [Fintype A] (policy behavior : Pol S A) (s : S) : ℝ :=
  ∑ a, policy s a * (policy s a / behavior s a - 1)

noncomputable def policyObjective {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) (actual : MDP S A) (behavior : Pol S A)
    (alpha : ℝ) (policy : Pol S A) : ℝ :=
  discountedReturn (empiricalMDP samples actual) policy -
    alpha / (1 - actual.discount) *
      ∑ s, discountedOccupancy (empiricalMDP samples actual) policy s *
        cqlDivergence policy behavior s

def isPolicyDistribution {S A : Type} [Fintype A] (policy : Pol S A) : Prop :=
  ∀ s, (∀ a, 0 ≤ policy s a) ∧ ∑ a, policy s a = 1

def isMdpDistribution {S A : Type} [Fintype S] [Fintype A] (mdp : MDP S A) : Prop :=
  (∀ s a t, 0 ≤ mdp.transition s a t) ∧
  (∀ s a, ∑ t, mdp.transition s a t = 1) ∧
  (∀ s, 0 ≤ mdp.initial s) ∧
  (∑ s, mdp.initial s = 1)

noncomputable def concentrationHypothesis {S A : Type} [Fintype S] [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) (actual : MDP S A)
    (rewardConstant transitionConstant : ℝ) : Prop :=
  0 ≤ rewardConstant ∧
  0 ≤ transitionConstant ∧
  (∀ s a, stateActionCount samples s a > 0 →
    |empiricalReward samples s a - actual.reward s a| ≤
      rewardConstant / Real.sqrt (stateActionCount samples s a : ℝ)) ∧
  (∀ s a, stateActionCount samples s a > 0 →
    ∑ t, |empiricalTransition samples s a t - actual.transition s a t| ≤
      transitionConstant / Real.sqrt (stateActionCount samples s a : ℝ))

def optimizesPolicyOptimality {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) (actual : MDP S A) (behavior : Pol S A)
    (alpha : ℝ) (policyStar : Pol S A) : Prop :=
  ∀ candidate : Pol S A, isPolicyDistribution candidate →
    policyObjective samples actual behavior alpha candidate ≤
      policyObjective samples actual behavior alpha policyStar

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (samples : List (Sample S A)) (actual : MDP S A)
    (policyStar behavior : Pol S A)
    (alpha rewardConstant transitionConstant delta rmax : ℝ),
    0 < actual.discount ∧ actual.discount < 1 ∧
    0 ≤ alpha ∧ 0 < delta ∧ delta < 1 ∧ 0 ≤ rmax ∧
    isMdpDistribution actual ∧
    isPolicyDistribution policyStar ∧
    isPolicyDistribution behavior ∧
    behavior = empiricalBehavior samples ∧
    (∀ s, stateCount samples s > 0) ∧
    (∀ s a, behavior s a > 0) ∧
    (∀ s a, |actual.reward s a| ≤ rmax) ∧
    concentrationHypothesis samples actual rewardConstant transitionConstant ∧
    optimizesPolicyOptimality samples actual behavior alpha policyStar →
    discountedReturn actual policyStar ≥
      discountedReturn actual behavior -
        2 * (rewardConstant / (1 - actual.discount) +
          actual.discount * rmax * transitionConstant /
            (1 - actual.discount) ^ 2) *
          ∑ s, discountedOccupancy (empiricalMDP samples actual)
              policyStar s *
            (Real.sqrt (Fintype.card A : ℝ) /
              Real.sqrt (stateCount samples s : ℝ) *
              Real.sqrt (cqlDivergence policyStar behavior s + 1)) +
        alpha / (1 - actual.discount) *
          ∑ s, discountedOccupancy (empiricalMDP samples actual)
              policyStar s *
            cqlDivergence policyStar behavior s

end Audit.A3764s7
