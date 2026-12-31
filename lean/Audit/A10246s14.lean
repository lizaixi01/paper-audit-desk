import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s14

open scoped BigOperators

def IsProb {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1

structure FiniteMDP (S A : Type*) [Fintype S] [Fintype A] where
  μ : S → ℝ
  hμ : IsProb μ
  P : S → A → S → ℝ
  hP : ∀ s a, IsProb (P s a)
  R : S → A → S → ℝ
  γ : ℝ
  hγ0 : 0 ≤ γ
  hγ1 : γ < 1

def IsStationaryPolicy {S A : Type*} [Fintype A]
    (π : S → A → ℝ) : Prop :=
  ∀ s, IsProb (π s)

def stepDist {S A : Type*} [Fintype S] [Fintype A]
    (mdp : FiniteMDP S A) (π : S → A → ℝ) (p : S → ℝ) : S → ℝ :=
  fun s' => ∑ s, p s * (∑ a, π s a * mdp.P s a s')

def stateDistFrom {S A : Type*} [Fintype S] [Fintype A]
    (mdp : FiniteMDP S A) (π : S → A → ℝ) (p0 : S → ℝ) : ℕ → S → ℝ
  | 0 => p0
  | n + 1 => stepDist mdp π (stateDistFrom mdp π p0 n)

def expectedReward {S A : Type*} [Fintype S] [Fintype A]
    (mdp : FiniteMDP S A) (π : S → A → ℝ) (p : S → ℝ) : ℝ :=
  ∑ s, p s *
    (∑ a, π s a *
      (∑ s', mdp.P s a s' * mdp.R s a s'))

def pointMass {S : Type*} [DecidableEq S] (s0 : S) : S → ℝ :=
  fun s => if s = s0 then 1 else 0

noncomputable def discountedReturn {S A : Type*} [Fintype S] [Fintype A]
    (mdp : FiniteMDP S A) (π : S → A → ℝ) : ℝ :=
  ∑' n : ℕ,
    mdp.γ ^ n * expectedReward mdp π (stateDistFrom mdp π mdp.μ n)

noncomputable def valueFunction {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] (mdp : FiniteMDP S A) (π : S → A → ℝ) (s0 : S) : ℝ :=
  ∑' n : ℕ,
    mdp.γ ^ n *
      expectedReward mdp π (stateDistFrom mdp π (pointMass s0) n)

noncomputable def actionValueFunction {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] (mdp : FiniteMDP S A) (π : S → A → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s',
    mdp.P s a s' *
      (mdp.R s a s' + mdp.γ * valueFunction mdp π s')

noncomputable def advantageFunction {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] (mdp : FiniteMDP S A) (π : S → A → ℝ) (s : S) (a : A) : ℝ :=
  actionValueFunction mdp π s a - valueFunction mdp π s

noncomputable def discountedStateMass {S A : Type*} [Fintype S] [Fintype A]
    (mdp : FiniteMDP S A) (π : S → A → ℝ) (s : S) : ℝ :=
  (1 - mdp.γ) *
    ∑' n : ℕ,
      mdp.γ ^ n * stateDistFrom mdp π mdp.μ n s

noncomputable def surrogateValue {S A : Type*} [Fintype S] [Fintype A]
    [DecidableEq S] (mdp : FiniteMDP S A)
    (π π' : S → A → ℝ) : ℝ :=
  (1 / (1 - mdp.γ)) *
    ∑ s, discountedStateMass mdp π s *
      (∑ a, π' s a * advantageFunction mdp π s a)

noncomputable def FirstOrderSurrogateAgreement
    {S A Θ : Type*} [Fintype S] [Fintype A] [DecidableEq S]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (mdp : FiniteMDP S A) (πparam : Θ → S → A → ℝ) (θ0 : Θ) : Prop :=
  Filter.Tendsto
    (fun θ : Θ =>
      (discountedReturn mdp (πparam θ) -
        discountedReturn mdp (πparam θ0) -
        surrogateValue mdp (πparam θ0) (πparam θ)) / ‖θ - θ0‖)
    (nhdsWithin θ0 {x : Θ | x ≠ θ0})
    (nhds (0 : ℝ))

noncomputable def claim_1 : Prop :=
  ∀ (S A Θ : Type) [Fintype S] [Fintype A] [DecidableEq S]
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (mdp : FiniteMDP S A) (πparam : Θ → S → A → ℝ) (θ0 : Θ),
    (∀ θ, IsStationaryPolicy (πparam θ)) →
    (∀ s a, DifferentiableAt ℝ (fun θ : Θ => πparam θ s a) θ0) →
    FirstOrderSurrogateAgreement mdp πparam θ0

end Audit.A10246s14
