import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s2

noncomputable def CQLDivergence
    {State Action : Type} [Fintype Action]
    (policy behavior : State → Action → ℝ)
    (state : State) : ℝ :=
  ∑ action : Action,
    policy state action * (policy state action / behavior state action - 1)

def IsOptimalPolicy
    {Policy : Type} (objective : Policy → ℝ) (candidate : Policy) : Prop :=
  ∀ other : Policy, objective candidate ≥ objective other

noncomputable def claim_1 : Prop :=
  ∀ (State Action : Type) [Fintype State] [Fintype Action]
    (QhatFixedPoint : Prop)
    (rho : State → ℝ)
    (behavior : State → Action → ℝ)
    (Vhat : (State → Action → ℝ) → State → ℝ)
    (Jempirical : (State → Action → ℝ) → ℝ)
    (stateMarginal : (State → Action → ℝ) → State → ℝ)
    (alpha gamma : ℝ),
    QhatFixedPoint →
    let policyStar : State → Action → ℝ := fun _ _ => 0
    let expectedValue : (State → Action → ℝ) → ℝ := fun policy =>
      ∑ state : State, rho state * Vhat policy state
    let regularizedObjective : (State → Action → ℝ) → ℝ := fun policy =>
      Jempirical policy -
        alpha / (1 - gamma) *
          ∑ state : State,
            stateMarginal policy state * CQLDivergence policy behavior state
    IsOptimalPolicy expectedValue policyStar ↔
      IsOptimalPolicy regularizedObjective policyStar

end Audit.A3829s2
