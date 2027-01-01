import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s35

def isProb {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x : α, 0 ≤ p x ∧ p x ≤ 1) ∧ (∑ x : α, p x) = 1

def isKernel {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) : Prop :=
  ∀ (s : S) (a : A), isProb (fun s' : S => P s a s')

def isPolicy {S A : Type} [Fintype S] [Fintype A]
    (π : S → A → ℝ) : Prop :=
  ∀ (s : S), isProb (fun a : A => π s a)

def transitionMatrix {S A : Type} [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (s' s : S) : ℝ :=
  ∑ a : A, P s a s' * π s a

def stateAt {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) :
    ℕ → S → ℝ
  | 0 => μ
  | Nat.succ n =>
      fun s' : S =>
        ∑ s : S, transitionMatrix P π s' s * stateAt P π μ n s

noncomputable def discountedState {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ)
    (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * stateAt P π μ n s

noncomputable def totalVariation {S A : Type} [Fintype A]
    (π' π : S → A → ℝ) (s : S) : ℝ :=
  (1 / 2) * ∑ a : A, |π' s a - π s a|

def transitionDifference {S A : Type} [Fintype A]
    (P : S → A → S → ℝ) (π' π : S → A → ℝ) (s' s : S) : ℝ :=
  transitionMatrix P π' s' s - transitionMatrix P π s' s

noncomputable def deltaActionL1 {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (π' π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s' : S,
    |∑ s : S,
      transitionDifference P π' π s' s *
        discountedState γ P π μ s|

noncomputable def deltaAbsoluteSum {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (π' π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s : S,
    ∑ s' : S,
      |transitionDifference P π' π s' s| *
        discountedState γ P π μ s

noncomputable def policyTransitionAbsoluteSum {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (π' π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s : S,
    ∑ s' : S,
      |∑ a : A, P s a s' * (π' s a - π s a)| *
        discountedState γ P π μ s

noncomputable def nonnegativeTransitionSum {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (π' π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s : S,
    ∑ a : A,
      ∑ s' : S,
        P s a s' * |π' s a - π s a| *
          discountedState γ P π μ s

noncomputable def policyDifferenceSum {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (π' π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s : S,
    ∑ a : A,
      |π' s a - π s a| * discountedState γ P π μ s

noncomputable def expectedTotalVariation {S A : Type} [Fintype S] [Fintype A]
    (γ : ℝ) (P : S → A → S → ℝ) (π' π : S → A → ℝ) (μ : S → ℝ) : ℝ :=
  ∑ s : S,
    discountedState γ P π μ s * totalVariation π' π s

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (γ : ℝ) (μ : S → ℝ) (P : S → A → S → ℝ) (π' π : S → A → ℝ),
    (0 ≤ γ ∧ γ < 1) →
    isProb μ →
    isKernel P →
    isPolicy π' →
    isPolicy π →
    (deltaActionL1 γ P π' π μ ≤ deltaAbsoluteSum γ P π' π μ ∧
     deltaAbsoluteSum γ P π' π μ = policyTransitionAbsoluteSum γ P π' π μ ∧
     policyTransitionAbsoluteSum γ P π' π μ ≤ nonnegativeTransitionSum γ P π' π μ ∧
     nonnegativeTransitionSum γ P π' π μ = policyDifferenceSum γ P π' π μ ∧
     policyDifferenceSum γ P π' π μ = 2 * expectedTotalVariation γ P π' π μ)

end Audit.A10246s35
