import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s3

noncomputable def cqlDState (S A : Type) [Fintype S] [Fintype A] (γ : ℝ)
    (pb : S → A → ℝ) (T : S → A → S → ℝ) (dβ : S → ℝ) : Prop :=
  ∃ ρ : S → ℝ, (∀ s, 0 ≤ ρ s) ∧ (∑ s, ρ s = 1) ∧
    ∀ s', dβ s' = (1 - γ) * ρ s' + γ * ∑ s, ∑ a, dβ s * pb s a * T s a s'

noncomputable def cqlDBellman (S A : Type) [Fintype S] [Fintype A] (γ : ℝ)
    (r : S → A → ℝ) (T : S → A → S → ℝ) (π : S → A → ℝ)
    (Q : S × A → ℝ) : S × A → ℝ :=
  fun p => r p.1 p.2 + γ * ∑ s', T p.1 p.2 s' * ∑ a', π s' a' * Q (s', a')

noncomputable def cqlDIsMinimizer (S A : Type) [Fintype S] [Fintype A] (n : ℕ)
    (F : Matrix (S × A) (Fin n) ℝ) (dβ : S → ℝ) (pb μ π : S → A → ℝ) (α : ℝ)
    (target : S × A → ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ w' : Fin n → ℝ,
    α * (∑ p : S × A, dβ p.1 * μ p.1 p.2 * (∑ j, F p j * w' j))
      - α * (∑ p : S × A, dβ p.1 * pb p.1 p.2 * (∑ j, F p j * w' j))
      + (1 / 2) * (∑ p : S × A, dβ p.1 * pb p.1 p.2 *
          ((∑ j, F p j * w' j) - target p) ^ 2)
    ≤
    α * (∑ p : S × A, dβ p.1 * μ p.1 p.2 * (∑ j, F p j * w j))
      - α * (∑ p : S × A, dβ p.1 * pb p.1 p.2 * (∑ j, F p j * w j))
      + (1 / 2) * (∑ p : S × A, dβ p.1 * pb p.1 p.2 *
          ((∑ j, F p j * w j) - target p) ^ 2)

noncomputable def claim_1 : Prop :=
  ∀ (S A : Type) (_ : Fintype S) (_ : Fintype A) (_ : DecidableEq S) (_ : DecidableEq A)
    (_ : Nonempty S) (_ : Nonempty A) (n : ℕ),
  ∀ (γ Rmax : ℝ) (r : S → A → ℝ) (T : S → A → S → ℝ)
    (pb π μ : S → A → ℝ) (dβ : S → ℝ) (F : Matrix (S × A) (Fin n) ℝ),
  ∀ (Qhat Q : ℕ → S × A → ℝ) (w : ℕ → Fin n → ℝ) (α : ℕ → ℝ),
  0 < γ → γ < 1 → 0 ≤ Rmax →
  (∀ s a, |r s a| ≤ Rmax) →
  (∀ s a s', 0 ≤ T s a s') → (∀ s a, ∑ s', T s a s' = 1) →
  (∀ s a, 0 ≤ pb s a) → (∀ s, ∑ a, pb s a = 1) → (∀ s a, 0 < pb s a) →
  (∀ s a, 0 ≤ π s a) → (∀ s, ∑ a, π s a = 1) →
  (∀ s a, 0 ≤ μ s a) → (∀ s, ∑ a, μ s a = 1) →
  (∀ s, 0 ≤ dβ s) → (∑ s, dβ s = 1) →
  cqlDState S A γ pb T dβ →
  let D : Matrix (S × A) (S × A) ℝ := Matrix.diagonal (fun p => dβ p.1 * pb p.1 p.2)
  let M : Matrix (S × A) (S × A) ℝ := F * (F.transpose * D * F)⁻¹ * F.transpose
  let g : S × A → ℝ := fun p => (π p.1 p.2 - pb p.1 p.2) / pb p.1 p.2
  let dvec : S × A → ℝ := fun p => dβ p.1 * pb p.1 p.2
  IsUnit (F.transpose * D * F) →
  (∀ k p, Qhat k p = ∑ j, F p j * (w k j)) →
  (∀ k, cqlDIsMinimizer S A n F dβ pb μ π (α k)
      (cqlDBellman S A γ r T π (Qhat k)) (w (k + 1))) →
  (∀ k, Q (k + 1) = cqlDBellman S A γ r T π (Q k)) →
  ∀ k : ℕ,
    α k ≥ max
      ((∑ p : S × A, dvec p * ((M - 1).mulVec (cqlDBellman S A γ r T π (Qhat k))) p) /
        (∑ p : S × A, dvec p * (M.mulVec (D.mulVec g)) p)) 0 →
    (∑ p : S × A, dβ p.1 * π p.1 p.2 * Qhat (k + 1) p)
      ≤ ∑ p : S × A, dβ p.1 * π p.1 p.2 * Q (k + 1) p

end Audit.A3829s3
