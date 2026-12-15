import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s8

open scoped BigOperators

noncomputable def return_J (S A : Type*) [Fintype S] [Fintype A]
    (r : S → A → ℝ) (T : S → A → S → ℝ) (γ : ℝ) (π : S → A → ℝ) (ρ : S → ℝ) : ℝ :=
  ∑' (n : ℕ), γ ^ n * ∑ s : S, ρ s * ∑ a : A, π s a * r s a

def claim_1 : Prop :=
  ∀ (S A : Type*) [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (r : S → A → ℝ) (T : S → A → S → ℝ) (γ : ℝ) (Rmax : ℝ)
    (rhat : S → A → ℝ) (That : S → A → S → ℝ)
    (πβhat : S → A → ℝ) (π : S → A → ℝ) (ρ : S → ℝ)
    (Dsa : S → A → ℕ) (Ds : S → ℕ)
    (Crδ CTδ : ℝ) (dπ : S → ℝ),
    0 < γ → γ < 1 →
    (∀ s a, |r s a| ≤ Rmax) →
    (∀ s a, 0 ≤ πβhat s a) →
    (∀ s, ∑ a, πβhat s a = 1) →
    (∀ s a, 0 ≤ π s a) →
    (∀ s, ∑ a, π s a = 1) →
    (∀ s, 0 ≤ ρ s) →
    (∑ s, ρ s = 1) →
    (∀ s, 0 ≤ dπ s) →
    (∑ s, dπ s = 1) →
    (∀ s a, |rhat s a - r s a| ≤ Crδ / Real.sqrt (Dsa s a)) →
    (∀ s a, ∑ s', |That s a s' - T s a s'| ≤ CTδ / Real.sqrt (Dsa s a)) →
    |return_J S A rhat That γ π ρ - return_J S A r T γ π ρ| ≤
      (Crδ / (1 - γ) + γ * Rmax * CTδ / (1 - γ) ^ 2) *
        ∑ s, dπ s * (Real.sqrt (Fintype.card A) / (Ds s) *
          Real.sqrt ((∑ a, π s a * (π s a / πβhat s a - 1)) + 1))

end Audit.A3829s8
