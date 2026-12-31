import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s25

open scoped BigOperators

noncomputable def transMat {S A : Type} [Fintype A]
    (P : S → A → S → ℝ) (π : S → A → ℝ) : Matrix S S ℝ :=
  fun s' s => ∑ a : A, P s a s' * π s a

noncomputable def pVec {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) (t : ℕ) : S → ℝ :=
  Matrix.mulVec ((transMat P π) ^ t) μ

noncomputable def dPi {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ) (γ : ℝ) : S → ℝ :=
  fun s => (1 - γ) * ∑' t : ℕ, (γ ^ t) * pVec P π μ t s

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S]
    (γ : ℝ), 0 ≤ γ → γ < 1 →
    ∀ (P : S → A → S → ℝ) (π : S → A → ℝ) (μ : S → ℝ),
      (∀ s a s', 0 ≤ P s a s' ∧ P s a s' ≤ 1) →
      (∀ s a, ∑ s' : S, P s a s' = 1) →
      (∀ s a, 0 ≤ π s a ∧ π s a ≤ 1) →
      (∀ s, ∑ a : A, π s a = 1) →
      (∀ s, 0 ≤ μ s ∧ μ s ≤ 1) →
      (∑ s : S, μ s = 1) →
      dPi P π μ γ =
        (fun s =>
          (1 - γ) *
            (Matrix.mulVec
              (((1 : Matrix S S ℝ) - γ • transMat P π)⁻¹) μ) s)

end Audit.A10246s25
