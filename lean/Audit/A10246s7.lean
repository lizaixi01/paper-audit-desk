import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s7

def IsProbability (α : Type) [Fintype α] (w : α → ℝ) : Prop :=
  (∀ x, 0 ≤ w x) ∧ (∑ x, w x) = 1

def IsTransition (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) : Prop :=
  ∀ s a, (∀ s', 0 ≤ P s a s') ∧ (∑ s', P s a s') = 1

def stateDistAt {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (μ : S → ℝ) (π : S → A → ℝ) :
    ℕ → S → ℝ
  | 0 => μ
  | n + 1 => fun s' =>
      ∑ s, stateDistAt P μ π n s *
        (∑ a, π s a * P s a s')

noncomputable def discountedState {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (μ : S → ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * stateDistAt P μ π n s

def claim_1 : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (μ : S → ℝ)
    (π : S → A → ℝ) (f : S → ℝ),
    (0 ≤ γ ∧ γ < 1) →
    IsProbability S μ →
    IsTransition S A P →
    (∀ s, IsProbability A (π s)) →
    let d : S → ℝ := discountedState γ P μ π;
    (1 - γ) * (∑ s, μ s * f s) +
      (∑ s, d s * (∑ a, π s a * (∑ s', P s a s' * (γ * f s')))) -
      (∑ s, d s * f s) = 0

end Audit.A10246s7
