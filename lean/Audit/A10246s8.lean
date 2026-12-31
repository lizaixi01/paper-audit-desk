import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s8

def IsPolicy {S A : Type} [Fintype A] (π : S → A → ℝ) : Prop :=
  (∀ s a, 0 ≤ π s a) ∧ (∀ s, ∑ a : A, π s a = 1)

def IsInitial {S : Type} [Fintype S] (μ : S → ℝ) : Prop :=
  (∀ s, 0 ≤ μ s) ∧ (∑ s : S, μ s = 1)

def IsTransition {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) : Prop :=
  (∀ s a s', 0 ≤ P s a s') ∧ (∀ s a, ∑ s' : S, P s a s' = 1)

noncomputable def policyTransition {S A : Type} [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (s : S) (s' : S) : ℝ :=
  ∑ a : A, π s a * P s a s'

noncomputable def stateProb {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) : ℕ → S → ℝ
  | 0 => μ
  | t + 1 => fun s' =>
      ∑ s : S, stateProb P π μ t s * policyTransition P π s s'

noncomputable def discountedVisit {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' t : ℕ, γ ^ t * stateProb P π μ t s

noncomputable def discountedReturn {S A : Type} [Fintype S] [Fintype A]
    (R : S → A → S → ℝ) (P : S → A → S → ℝ) (μ : S → ℝ)
    (γ : ℝ) (π : S → A → ℝ) : ℝ :=
  ∑' t : ℕ, γ ^ t *
    ∑ s : S, stateProb P π μ t s *
      ∑ a : A, π s a *
        ∑ s' : S, P s a s' * R s a s'

noncomputable def tvDiv {S : Type} [Fintype S] (d e : S → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ s : S, abs (d s - e s)

noncomputable def surrogateL {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ)
    (π : S → A → ℝ) (f : S → ℝ) (π' : S → A → ℝ) : ℝ :=
  ∑ s : S, discountedVisit P π μ γ s *
    ∑ a : A, π s a *
      ∑ s' : S, P s a s' *
        ((π' s a / π s a - 1) * (R s a s' + γ * f s' - f s))

noncomputable def epsilonF {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → S → ℝ)
    (γ : ℝ) (f : S → ℝ) (π' : S → A → ℝ) : ℝ :=
  sSup { y : ℝ | ∃ s : S,
    y = abs (∑ a : A, π' s a *
      ∑ s' : S, P s a s' * (R s a s' + γ * f s' - f s)) }

def claimCore (J' J0 L E D γ : ℝ) (same : Prop) : Prop :=
  (J' - J0 ≥ (1 / (1 - γ)) * (L - 2 * E * D)) ∧
  (J' - J0 ≤ (1 / (1 - γ)) * (L + 2 * E * D)) ∧
  (same →
    J' - J0 = 0 ∧
    (1 / (1 - γ)) * (L - 2 * E * D) = 0 ∧
    (1 / (1 - γ)) * (L + 2 * E * D) = 0)

def claim_1 : Prop :=
  ∀ {S A : Type} [Fintype S] [Fintype A] [Nonempty S],
    ∀ (R : S → A → S → ℝ) (P : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ),
      IsTransition P →
      IsInitial μ →
      (0 ≤ γ ∧ γ < 1) →
      ∀ (f : S → ℝ) (π' π : S → A → ℝ),
        IsPolicy π →
        IsPolicy π' →
        claimCore
          (discountedReturn R P μ γ π')
          (discountedReturn R P μ γ π)
          (surrogateL P R μ γ π f π')
          (epsilonF P R γ f π')
          (tvDiv
            (discountedVisit P π' μ γ)
            (discountedVisit P π μ γ))
          γ
          (π' = π)

end Audit.A10246s8
