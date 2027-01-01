import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s27

def distStep
    (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (p : S → ℝ) : S → ℝ :=
  fun s' => ∑ s : S, ∑ a : A, p s * π s a * P s a s'

def distIter
    (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) :
    ℕ → S → ℝ
  | 0 => μ
  | n + 1 => distStep S A P π (distIter S A P π μ n)

noncomputable def occupancy
    (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) (γ : ℝ) :
    S → ℝ :=
  fun s => (1 - γ) * ∑' t : ℕ, γ ^ t * distIter S A P π μ t s

noncomputable def discReturn
    (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) (γ : ℝ)
    (R : S → A → S → ℝ) : ℝ :=
  (1 / (1 - γ)) *
    ∑ s : S, occupancy S A P π μ γ s *
      ∑ a : A, π s a *
        ∑ s' : S, P s a s' * R s a s'

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (γ : ℝ) (R : S → A → S → ℝ) (P : S → A → S → ℝ)
    (μ : S → ℝ) (π : S → A → ℝ) (f : S → ℝ),
    0 ≤ γ →
    γ < 1 →
    (∀ s : S, 0 ≤ μ s ∧ μ s ≤ 1) →
    (∑ s : S, μ s = 1) →
    (∀ s : S, ∀ a : A, ∀ s' : S, 0 ≤ P s a s' ∧ P s a s' ≤ 1) →
    (∀ s : S, ∀ a : A, ∑ s' : S, P s a s' = 1) →
    (∀ s : S, ∀ a : A, 0 ≤ π s a ∧ π s a ≤ 1) →
    (∀ s : S, ∑ a : A, π s a = 1) →
    discReturn S A P π μ γ R =
      (∑ s : S, μ s * f s) +
      discReturn S A P π μ γ
        (fun s a s' => R s a s' + γ * f s' - f s)

end Audit.A10246s27
