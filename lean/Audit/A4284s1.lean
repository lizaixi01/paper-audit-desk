import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Iterate

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4284s1

/-- Theorem D.3, arXiv:2006.04779v3, Appendix D.2.
The guarantee ranges over all target policies for one fixed choice of ν.
We compare exact and ν-CQL evaluation from the same arbitrary initial table. -/
def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (T : S → A → S → ℝ) (r : S → A → ℝ) (γ : ℝ)
    (β ν Q₀ : S → A → ℝ),
    0 < γ → γ < 1 →
    (∀ s a t, 0 ≤ T s a t) → (∀ s a, (∑ t, T s a t) = 1) →
    (∃ Rmax : ℝ, ∀ s a, |r s a| ≤ Rmax) →
    (∀ s a, 0 < β s a) → (∀ s, (∑ a, β s a) = 1) →
    (∀ s a, 0 ≤ ν s a) → (∀ s, (∑ a, ν s a) = 1) →
    (∀ (π : S → A → ℝ), (∀ s a, 0 ≤ π s a) → (∀ s, (∑ a, π s a) = 1) →
      ∀ (α : ℝ), 0 < α → ∀ (k : ℕ), 0 < k →
        let V := fun (Q : S → A → ℝ) (s : S) => ∑ a, π s a * Q s a
        let B := fun (Q : S → A → ℝ) (s : S) (a : A) =>
          r s a + γ * (∑ t, T s a t * V Q t)
        -- Equation (20), with μ = π as in (21).
        let C := fun (Q : S → A → ℝ) (s : S) (a : A) =>
          B Q s a - α * ((π s a - ν s a) / β s a)
        ∀ s, V (C^[k + 1] Q₀) s ≤ V (B^[k + 1] Q₀) s) →
    ν = β

end Audit.A4284s1
