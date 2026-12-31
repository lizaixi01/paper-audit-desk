import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s5

open scoped BigOperators

structure MDP (nS nA : Nat) where
  R : Fin nS → Fin nA → Fin nS → ℝ
  P : Fin nS → Fin nA → Fin nS → ℝ
  μ : Fin nS → ℝ
  P_nonneg : ∀ (s : Fin nS) (a : Fin nA) (s' : Fin nS), 0 ≤ P s a s'
  P_sum : ∀ (s : Fin nS) (a : Fin nA), (∑ s' : Fin nS, P s a s') = 1
  μ_nonneg : ∀ (s : Fin nS), 0 ≤ μ s
  μ_sum : (∑ s : Fin nS, μ s) = 1

structure Policy (nS nA : Nat) where
  prob : Fin nS → Fin nA → ℝ
  nonneg : ∀ (s : Fin nS) (a : Fin nA), 0 ≤ prob s a
  sum_one : ∀ (s : Fin nS), (∑ a : Fin nA, prob s a) = 1

noncomputable def policyTransition {nS nA : Nat} (M : MDP nS nA) (π : Policy nS nA) (s s' : Fin nS) : ℝ :=
  ∑ a : Fin nA, π.prob s a * M.P s a s'

noncomputable def beliefStep {nS nA : Nat} (M : MDP nS nA) (π : Policy nS nA) (p : Fin nS → ℝ) (s' : Fin nS) : ℝ :=
  ∑ s : Fin nS, p s * policyTransition M π s s'

noncomputable def stateDistAt {nS nA : Nat} (M : MDP nS nA) (π : Policy nS nA) (init : Fin nS → ℝ) (t : Nat) : Fin nS → ℝ :=
  ((beliefStep M π) ^[ t ]) init

noncomputable def discountedStateDist {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (π : Policy nS nA) (init : Fin nS → ℝ) (s : Fin nS) : ℝ :=
  (1 - γ) * ∑' t : Nat, (γ ^ t) * stateDistAt M π init t s

noncomputable def dπ {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (π : Policy nS nA) (s : Fin nS) : ℝ :=
  discountedStateDist M γ π M.μ s

noncomputable def JFrom {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (π : Policy nS nA) (init : Fin nS → ℝ) : ℝ :=
  (1 / (1 - γ)) *
    ∑ s : Fin nS,
      discountedStateDist M γ π init s *
        (∑ a : Fin nA,
          π.prob s a * (∑ s' : Fin nS, M.P s a s' * M.R s a s'))

noncomputable def J {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (π : Policy nS nA) : ℝ :=
  JFrom M γ π M.μ

def unitState {nS : Nat} (s0 : Fin nS) : Fin nS → ℝ :=
  fun s => if s = s0 then 1 else 0

noncomputable def value {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (π : Policy nS nA) (s : Fin nS) : ℝ :=
  JFrom M γ π (unitState s)

noncomputable def actionValue {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (π : Policy nS nA) (s : Fin nS) (a : Fin nA) : ℝ :=
  ∑ s' : Fin nS,
    M.P s a s' * (M.R s a s' + γ * value M γ π s')

noncomputable def advantage {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (π : Policy nS nA) (s : Fin nS) (a : Fin nA) : ℝ :=
  actionValue M γ π s a - value M γ π s

noncomputable def objective {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (πk π : Policy nS nA) : ℝ :=
  ∑ s : Fin nS,
    dπ M γ πk s *
      (∑ a : Fin nA, π.prob s a * advantage M γ πk s a)

noncomputable def klAt {nS nA : Nat} (π πk : Policy nS nA) (s : Fin nS) : ℝ :=
  ∑ a : Fin nA, π.prob s a * Real.log (π.prob s a / πk.prob s a)

noncomputable def avgKL {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (π πk : Policy nS nA) : ℝ :=
  ∑ s : Fin nS, dπ M γ πk s * klAt π πk s

def IsTRPOUpdate {nS nA : Nat} (M : MDP nS nA) (γ δ : ℝ) (PiTheta : Set (Policy nS nA)) (πk πkp1 : Policy nS nA) : Prop :=
  πkp1 ∈ PiTheta ∧ avgKL M γ πkp1 πk ≤ δ ∧
    (∀ π : Policy nS nA,
      π ∈ PiTheta → avgKL M γ π πk ≤ δ →
        objective M γ πk π ≤ objective M γ πk πkp1)

noncomputable def epsilon {nS nA : Nat} (M : MDP nS nA) (γ : ℝ) (πk πkp1 : Policy nS nA) : ℝ :=
  sSup (Set.range (fun s : Fin nS =>
    |(∑ a : Fin nA, πkp1.prob s a * advantage M γ πk s a)|))

def claim_1 : Prop :=
  ∀ (nS nA : Nat), 0 < nS → 0 < nA →
    ∀ (M : MDP nS nA) (γ δ : ℝ),
      0 ≤ γ → γ < 1 → 0 < δ →
        ∀ (PiTheta : Set (Policy nS nA)) (πk πkp1 : Policy nS nA),
          πk ∈ PiTheta →
          IsTRPOUpdate M γ δ PiTheta πk πkp1 →
            J M γ πkp1 - J M γ πk ≥
              (-(Real.sqrt (2 * δ) * γ * epsilon M γ πk πkp1)) / ((1 - γ) ^ 2)

end Audit.A10246s5
