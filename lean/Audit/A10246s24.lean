import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s24

def IsProbabilityMass {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x : X, 0 ≤ p x) ∧ ∑ x : X, p x = 1

def IsTransitionKernel {S A : Type} [Fintype S]
    (P : S → A → S → ℝ) : Prop :=
  ∀ (s : S) (a : A), IsProbabilityMass (fun s' : S => P s a s')

def IsStationaryPolicy {S A : Type} [Fintype A]
    (π : S → A → ℝ) : Prop :=
  ∀ s : S, IsProbabilityMass (fun a : A => π s a)

noncomputable def stateAfter {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) :
    ℕ → S → ℝ
  | 0 => μ
  | Nat.succ t => fun s' =>
      ∑ s : S,
        stateAfter P π μ t s *
          ∑ a : A, π s a * P s a s'

noncomputable def occupancy {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) (γ : ℝ) :
    S → ℝ :=
  fun s => (1 - γ) * ∑' t : ℕ, γ ^ t * stateAfter P π μ t s

noncomputable def expectedStepReward {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) (t : ℕ) : ℝ :=
  ∑ s : S,
    stateAfter P π μ t s *
      ∑ a : A,
        π s a * ∑ s' : S, P s a s' * R s a s'

noncomputable def policyReturn {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) (γ : ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t * expectedStepReward R P π μ t

noncomputable def occupancyReturn {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ)
    (π : S → A → ℝ) (μ : S → ℝ) (γ : ℝ) : ℝ :=
  (1 / (1 - γ)) *
    ∑ s : S,
      occupancy P π μ γ s *
        ∑ a : A,
          π s a * ∑ s' : S, P s a s' * R s a s'

def claim_1 : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ)
    (P : S → A → S → ℝ)
    (μ : S → ℝ)
    (π : S → A → ℝ)
    (γ : ℝ),
    IsTransitionKernel P →
    IsProbabilityMass μ →
    IsStationaryPolicy π →
    0 ≤ γ →
    γ < 1 →
    policyReturn R P π μ γ =
      occupancyReturn R P π μ γ

end Audit.A10246s24
