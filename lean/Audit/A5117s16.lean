import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s16

open Finset

/-- Finite set partitions into exactly p nonempty blocks. -/
noncomputable def partitionsOf {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (p : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact Finset.univ.filter (fun P =>
    P.card = p ∧ (∀ B ∈ P, B.Nonempty ∧ B ⊆ s) ∧
      ∀ x ∈ s, ∃! B, B ∈ P ∧ x ∈ B)

/-- The partition sum in (9), including the sum over its distinguished block. -/
noncomputable def equationNineSum (n : ℕ) (a lam : ℝ) (v : ℕ) : ℝ :=
  ∑ p ∈ Finset.Icc 1 n,
    ∑ P ∈ partitionsOf (Finset.univ : Finset (Fin n)) p,
      (∑ B ∈ P, (B.card : ℝ)) *
        (lam * v) ^ (p - 1) *
        ∏ B ∈ P, (a * (B.card : ℝ)) ^ (B.card - 1)

/-- Equation (9) of Appendix 4.1, with its reduction to (4):
the distinguished-block sum is n, and the remaining partition sum is the
Theorem 1 identity with all x_i equal to a. -/
def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (v₁ v₂ : ℕ) (a lam : ℝ),
    0 < a → 0 < lam →
      lam * (v₁ : ℝ) * ((1 + lam) ^ v₂ - 1) * equationNineSum n a lam (v₁ + v₂) =
        lam * (v₁ : ℝ) * ((1 + lam) ^ v₂ - 1) *
          (n : ℝ) * (lam * (v₁ + v₂) + (n : ℝ) * a) ^ (n - 1)

end Audit.A5117s16
