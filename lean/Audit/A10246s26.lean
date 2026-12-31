import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s26

noncomputable def weightedTransition {S A : Type} [Fintype A]
    (P : S → A → S → ℝ) (policy : S → A → ℝ) : S → S → ℝ :=
  fun s s' => ∑ a : A, policy s a * P s a s'

noncomputable def stateDistAt {S A : Type} [Fintype S] [Fintype A]
    (μ : S → ℝ) (P : S → A → S → ℝ) (policy : S → A → ℝ) : ℕ → S → ℝ
  | 0 => μ
  | t + 1 => fun s' =>
      ∑ s : S, stateDistAt μ P policy t s * weightedTransition P policy s s'

noncomputable def discountedStateDist {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (μ : S → ℝ) (P : S → A → S → ℝ) (policy : S → A → ℝ) : S → ℝ :=
  fun s => (1 - γ) * ∑' t : ℕ, γ ^ t * stateDistAt μ P policy t s

noncomputable def policyReturn {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (μ : S → ℝ) (P : S → A → S → ℝ) (policy : S → A → ℝ)
    (R : S → A → S → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t *
    (∑ s : S, stateDistAt μ P policy t s *
      (∑ a : A, policy s a *
        (∑ s' : S, P s a s' * R s a s')))

noncomputable def meanTDExpression {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (μ : S → ℝ) (P : S → A → S → ℝ) (policy : S → A → ℝ)
    (R : S → A → S → ℝ) (f : S → ℝ) : ℝ :=
  (1 / (1 - γ)) *
    ∑ s : S, ∑ a : A, ∑ s' : S,
      discountedStateDist γ μ P policy s * policy s a * P s a s' *
        (R s a s' + γ * f s' - f s)

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (γ : ℝ) (μ : S → ℝ) (P : S → A → S → ℝ) (R : S → A → S → ℝ)
    (policy : S → A → ℝ) (f : S → ℝ),
    0 ≤ γ →
    γ < 1 →
    (∀ s : S, 0 ≤ μ s ∧ μ s ≤ 1) →
    (∑ s : S, μ s = 1) →
    (∀ s : S, ∀ a : A, ∀ s' : S, 0 ≤ P s a s' ∧ P s a s' ≤ 1) →
    (∀ s : S, ∀ a : A, ∑ s' : S, P s a s' = 1) →
    (∀ s : S, ∀ a : A, 0 ≤ policy s a ∧ policy s a ≤ 1) →
    (∀ s : S, ∑ a : A, policy s a = 1) →
    policyReturn γ μ P policy R =
      (∑ s : S, μ s * f s) +
        meanTDExpression γ μ P policy R f

end Audit.A10246s26
