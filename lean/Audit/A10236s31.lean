import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s31

open scoped BigOperators
open Classical

noncomputable def sisSize (n : ℕ) (γ : ℝ) : ℕ :=
  Int.toNat (Int.floor (γ * (n : ℝ)))

noncomputable def trueModel {p : ℕ} (β : Fin p → ℝ) : Set (Fin p) :=
  {i | β i ≠ 0}

noncomputable def sisRank {p : ℕ} (w : Fin p → ℝ) (i : Fin p) : ℕ :=
  (Finset.univ.filter (fun j : Fin p => |w j| > |w i|)).card +
  (Finset.univ.filter (fun j : Fin p => |w j| = |w i| ∧ j.val < i.val)).card

noncomputable def sisModel {p : ℕ} (d : ℕ) (w : Fin p → ℝ) : Set (Fin p) :=
  {i | sisRank w i < d}

noncomputable def sisOmega {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) : Fin p → ℝ :=
  fun i => ∑ k : Fin n, X k i * y k

noncomputable def linearResponse {n p : ℕ}
    (X : Fin n → Fin p → ℝ) (β : Fin p → ℝ) (ε : Fin n → ℝ) : Fin n → ℝ :=
  fun k => (∑ i : Fin p, X k i * β i) + ε k

noncomputable def sisIncluded {n p : ℕ}
    (β : Fin p → ℝ) (d : ℕ)
    (X : Fin n → Fin p → ℝ) (ε : Fin n → ℝ) : Prop :=
  trueModel β ⊆ sisModel d (sisOmega X (linearResponse X β ε))

noncomputable def claim_1 : Prop :=
  ∀ (n p : ℕ) (β : Fin p → ℝ) (γ₁ γ₂ : ℝ),
    0 < n →
    n < p →
    1 ≤ γ₁ →
    1 ≤ γ₂ →
    sisSize n γ₁ ≤ sisSize n γ₂ →
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
      MeasureTheory.IsProbabilityMeasure μ →
      ∀ (X : Ω → Fin n → Fin p → ℝ) (ε : Ω → Fin n → ℝ),
        (∀ (k : Fin n) (i : Fin p), Measurable (fun ω => X ω k i)) →
        (∀ (k : Fin n), Measurable (fun ω => ε ω k)) →
        μ {ω | sisIncluded β (sisSize n γ₁) (X ω) (ε ω)} ≤
          μ {ω | sisIncluded β (sisSize n γ₂) (X ω) (ε ω)}

end Audit.A10236s31
