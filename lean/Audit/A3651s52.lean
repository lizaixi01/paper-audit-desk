import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3651s52

noncomputable def empR2 {n : ℕ} (y fitted : EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 - ‖y - fitted‖ ^ 2 / ‖y‖ ^ 2

noncomputable def claim_1 : Prop :=
  ∀ (m n : ℕ) (X : Fin m → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)),
    (∑ i : Fin n, y i = 0) →
    (∀ j : Fin m, ∑ i : Fin n, (X j) i = 0) →
    (∀ j : Fin m, ‖X j‖ = 1) →
    LinearIndependent ℝ X →
    ∀ (k : ℕ), 1 ≤ k → k ≤ m →
    ∀ (A : Finset (Fin m)), A.card = k →
    ∀ (μPrev μOLS μCur : EuclideanSpace ℝ (Fin n)),
    μPrev ∈ Submodule.span ℝ ((A : Set (Fin m)).image X) →
    μOLS ∈ Submodule.span ℝ ((A : Set (Fin m)).image X) →
    (∀ v ∈ Submodule.span ℝ ((A : Set (Fin m)).image X),
      inner ℝ (y - μOLS) v = 0) →
    ∃ (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧
    μCur = μPrev + ρ • (μOLS - μPrev) ∧
    y ≠ 0 →
    empR2 y μOLS - empR2 y μCur =
      (1 - ρ ^ 2) / (ρ * (2 - ρ)) * (empR2 y μCur - empR2 y μPrev)

end Audit.A3651s52
