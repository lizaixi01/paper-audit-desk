import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s6

structure StationaryPolicy (S A : Type*) [Fintype A] where
  prob : S → A → ℝ
  prob_nonneg : ∀ s a, 0 ≤ prob s a
  prob_sum : ∀ s, (∑ a, prob s a) = 1

structure CMDP (S A : Type*) [Fintype S] [Fintype A] where
  gamma : ℝ
  gamma_nonneg : 0 ≤ gamma
  gamma_lt_one : gamma < 1
  reward : S → A → S → ℝ
  trans : S → A → S → ℝ
  trans_nonneg : ∀ s a s', 0 ≤ trans s a s'
  trans_sum : ∀ s a, (∑ s', trans s a s') = 1
  mu : S → ℝ
  mu_nonneg : ∀ s, 0 ≤ mu s
  mu_sum : (∑ s, mu s) = 1
  num_constraints : ℕ
  cost : Fin num_constraints → S → A → S → ℝ
  limit : Fin num_constraints → ℝ

def nextDist {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π : StationaryPolicy S A) (p : S → ℝ) : S → ℝ :=
  fun s' => ∑ s, ∑ a, p s * π.prob s a * M.trans s a s'

def stateDistAtFrom {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π : StationaryPolicy S A) (p : S → ℝ) : ℕ → S → ℝ
  | 0 => p
  | n + 1 => nextDist M π (stateDistAtFrom M π p n)

noncomputable def occupancyFrom {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π : StationaryPolicy S A) (p : S → ℝ) (s : S) : ℝ :=
  (1 - M.gamma) * ∑' t : ℕ, M.gamma ^ t * stateDistAtFrom M π p t s

noncomputable def discountedReturnOf {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π : StationaryPolicy S A)
    (F : S → A → S → ℝ) (init : S → ℝ) : ℝ :=
  (1 / (1 - M.gamma)) *
    ∑ s, occupancyFrom M π init s *
      ∑ a, π.prob s a * ∑ s', M.trans s a s' * F s a s'

noncomputable def rewardReturn {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π : StationaryPolicy S A) : ℝ :=
  discountedReturnOf M π M.reward M.mu

noncomputable def costReturn {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (i : Fin M.num_constraints)
    (π : StationaryPolicy S A) : ℝ :=
  discountedReturnOf M π (M.cost i) M.mu

noncomputable def pointMass {S : Type*} (s : S) : S → ℝ :=
  letI : DecidableEq S := Classical.decEq S
  fun x => if x = s then (1 : ℝ) else 0

noncomputable def valueReward {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π : StationaryPolicy S A) (s : S) : ℝ :=
  discountedReturnOf M π M.reward (pointMass s)

noncomputable def valueCost {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (i : Fin M.num_constraints)
    (π : StationaryPolicy S A) (s : S) : ℝ :=
  discountedReturnOf M π (M.cost i) (pointMass s)

noncomputable def actionValueReward {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  ∑ s', M.trans s a s' * (M.reward s a s' + M.gamma * valueReward M π s')

noncomputable def actionValueCost {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (i : Fin M.num_constraints)
    (π : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  ∑ s', M.trans s a s' * (M.cost i s a s' + M.gamma * valueCost M i π s')

noncomputable def advantageReward {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  actionValueReward M π s a - valueReward M π s

noncomputable def advantageCost {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (i : Fin M.num_constraints)
    (π : StationaryPolicy S A) (s : S) (a : A) : ℝ :=
  actionValueCost M i π s a - valueCost M i π s

noncomputable def actionKL {S A : Type*} [Fintype S] [Fintype A]
    (π' π : StationaryPolicy S A) (s : S) : ℝ :=
  ∑ a, π'.prob s a * Real.log (π'.prob s a / π.prob s a)

noncomputable def averageKL {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (π' π : StationaryPolicy S A) : ℝ :=
  ∑ s, occupancyFrom M π M.mu s * actionKL π' π s

noncomputable def surrogateObjective {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (πk π : StationaryPolicy S A) : ℝ :=
  ∑ s, occupancyFrom M πk M.mu s *
    ∑ a, π.prob s a * advantageReward M πk s a

noncomputable def surrogateConstraint {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (πk π : StationaryPolicy S A)
    (i : Fin M.num_constraints) : ℝ :=
  (1 / (1 - M.gamma)) *
    ∑ s, occupancyFrom M πk M.mu s *
      ∑ a, π.prob s a * advantageCost M i πk s a

noncomputable def epsilonConstraint {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (πk π' : StationaryPolicy S A)
    (i : Fin M.num_constraints) : ℝ :=
  sSup (Set.range (fun s : S =>
    |∑ a, π'.prob s a * advantageCost M i πk s a|))

def relatedByCPO {S A : Type*} [Fintype S] [Fintype A]
    (M : CMDP S A) (policySet : Set (StationaryPolicy S A)) (δ : ℝ)
    (πk πnext : StationaryPolicy S A) : Prop :=
  πk ∈ policySet ∧
  πnext ∈ policySet ∧
  (∀ i : Fin M.num_constraints,
    costReturn M i πk + surrogateConstraint M πk πnext i ≤ M.limit i) ∧
  averageKL M πnext πk ≤ δ ∧
  ∀ π : StationaryPolicy S A,
    π ∈ policySet →
    (∀ i : Fin M.num_constraints,
      costReturn M i πk + surrogateConstraint M πk π i ≤ M.limit i) →
    averageKL M π πk ≤ δ →
    surrogateObjective M πk π ≤ surrogateObjective M πk πnext

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (M : CMDP S A) (policySet : Set (StationaryPolicy S A)) (δ : ℝ),
    0 < δ →
    ∀ (πk πnext : StationaryPolicy S A),
      πk ∈ policySet →
      relatedByCPO M policySet δ πk πnext →
      ∀ i : Fin M.num_constraints,
        costReturn M i πnext ≤
          M.limit i +
            (Real.sqrt (2 * δ) * M.gamma * epsilonConstraint M πk πnext i) /
              ((1 - M.gamma) ^ 2)

end Audit.A10246s6
