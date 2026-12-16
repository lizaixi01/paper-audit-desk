import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3760s7

structure MDPData (S A : Type) where
  trans : S → A → S → ℝ
  reward : S → A → ℝ
  gamma : ℝ
  initDist : S → ℝ

def IsPolicy {S A : Type} [Fintype A] (pi : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ pi s a) ∧ ∀ s, ∑ a, pi s a = 1

noncomputable def stateProb {S A : Type} [Fintype S] [Fintype A] (pi : S → A → ℝ) (M : MDPData S A) : ℕ → S → ℝ
  | 0 => M.initDist
  | n + 1 => fun s' => ∑ s, ∑ a, stateProb pi M n s * pi s a * M.trans s a s'

noncomputable def discountedStateDist {S A : Type} [Fintype S] [Fintype A] (pi : S → A → ℝ) (M : MDPData S A) (s : S) : ℝ :=
  ∑' n : ℕ, M.gamma ^ n * stateProb pi M n s

noncomputable def returnVal {S A : Type} [Fintype S] [Fintype A] (pi : S → A → ℝ) (M : MDPData S A) : ℝ :=
  ∑ s, discountedStateDist pi M s * ∑ a, pi s a * M.reward s a

noncomputable def countState {S A : Type} [DecidableEq S] (dataset : List (S × A × ℝ × S)) (s : S) : ℕ :=
  (dataset.filter fun t => t.1 = s).length

noncomputable def countStateAction {S A : Type} [DecidableEq S] [DecidableEq A] (dataset : List (S × A × ℝ × S)) (s : S) (a : A) : ℕ :=
  (dataset.filter fun t => t.1 = s ∧ t.2.1 = a).length

noncomputable def countStateActionNext {S A : Type} [DecidableEq S] [DecidableEq A] (dataset : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℕ :=
  (dataset.filter fun t => t.1 = s ∧ t.2.1 = a ∧ t.2.2.2 = s').length

noncomputable def empiricalBehavior {S A : Type} [DecidableEq S] [DecidableEq A] (dataset : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  (countStateAction dataset s a : ℝ) / (countState dataset s : ℝ)

noncomputable def empiricalReward {S A : Type} [DecidableEq S] [DecidableEq A] (dataset : List (S × A × ℝ × S)) (s : S) (a : A) : ℝ :=
  if countStateAction dataset s a = 0 then 0
  else ((dataset.filter fun t => t.1 = s ∧ t.2.1 = a).map fun t => t.2.2.1).sum / (countStateAction dataset s a : ℝ)

noncomputable def empiricalTrans {S A : Type} [DecidableEq S] [DecidableEq A] (dataset : List (S × A × ℝ × S)) (s : S) (a : A) (s' : S) : ℝ :=
  if countStateAction dataset s a = 0 then 0
  else (countStateActionNext dataset s a s' : ℝ) / (countStateAction dataset s a : ℝ)

noncomputable def empiricalMDP {S A : Type} [DecidableEq S] [DecidableEq A] (M : MDPData S A) (dataset : List (S × A × ℝ × S)) : MDPData S A where
  trans := empiricalTrans dataset
  reward := empiricalReward dataset
  gamma := M.gamma
  initDist := M.initDist

noncomputable def Dcql {S A : Type} [Fintype A] (pi beta : S → A → ℝ) (s : S) : ℝ :=
  ∑ a, pi s a * (pi s a / beta s a - 1)

noncomputable def penalizedObjective {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (alpha : ℝ) (pi : S → A → ℝ) (M : MDPData S A) (dataset : List (S × A × ℝ × S)) : ℝ :=
  returnVal pi (empiricalMDP M dataset)
    - alpha * (1 / (1 - M.gamma)) * ∑ s, discountedStateDist pi (empiricalMDP M dataset) s * Dcql pi (empiricalBehavior dataset) s

def IsOptimizingPolicy {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (alpha : ℝ) (piStar : S → A → ℝ) (M : MDPData S A) (dataset : List (S × A × ℝ × S)) : Prop :=
  IsPolicy piStar ∧ ∀ pi, IsPolicy pi →
    penalizedObjective alpha pi M dataset ≤ penalizedObjective alpha piStar M dataset

def ConcentrationAssumption {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : MDPData S A) (dataset : List (S × A × ℝ × S)) (Cr_delta CT_delta : ℝ) : Prop :=
  ∀ s a, 0 < countStateAction dataset s a →
    |empiricalReward dataset s a - M.reward s a| ≤ Cr_delta / Real.sqrt (countStateAction dataset s a : ℝ) ∧
    (∑ s', |empiricalTrans dataset s a s' - M.trans s a s'|) ≤ CT_delta / Real.sqrt (countStateAction dataset s a : ℝ)

noncomputable def samplingExpectation {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (piStar : S → A → ℝ) (M : MDPData S A) (dataset : List (S × A × ℝ × S)) : ℝ :=
  ∑ s, discountedStateDist piStar (empiricalMDP M dataset) s *
    (Real.sqrt (Fintype.card A : ℝ) / Real.sqrt (countState dataset s : ℝ) *
      Real.sqrt (Dcql piStar (empiricalBehavior dataset) s + 1))

noncomputable def dcqlExpectation {S A : Type} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (piStar : S → A → ℝ) (M : MDPData S A) (dataset : List (S × A × ℝ × S)) : ℝ :=
  ∑ s, discountedStateDist piStar (empiricalMDP M dataset) s * Dcql piStar (empiricalBehavior dataset) s

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (M : MDPData S A) (dataset : List (S × A × ℝ × S))
    (piStar : S → A → ℝ) (alpha Rmax Cr_delta CT_delta delta : ℝ),
    (∀ s a s', 0 ≤ M.trans s a s') → (∀ s a, ∑ s', M.trans s a s' = 1) →
    (∀ s, 0 ≤ M.initDist s) → (∑ s, M.initDist s = 1) →
    0 < M.gamma → M.gamma < 1 →
    (∀ s a, |M.reward s a| ≤ Rmax) → 0 ≤ Rmax →
    0 < delta → delta < 1 →
    (∀ s a, 0 < countState dataset s → 0 < empiricalBehavior dataset s a) →
    ConcentrationAssumption M dataset Cr_delta CT_delta →
    0 ≤ alpha →
    IsOptimizingPolicy alpha piStar M dataset →
    returnVal piStar M ≥ returnVal (empiricalBehavior dataset) M
      - 2 * (Cr_delta / (1 - M.gamma) + M.gamma * Rmax * CT_delta / (1 - M.gamma) ^ 2) * samplingExpectation piStar M dataset
      + alpha * (1 / (1 - M.gamma)) * dcqlExpectation piStar M dataset

end Audit.A3760s7
