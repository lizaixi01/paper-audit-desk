import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3760s7

open scoped BigOperators

def distribution {X : Type} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def transitionLaw {S A : Type} [Fintype S] (p : S → A → S → ℝ) : Prop :=
  (∀ s a t, 0 ≤ p s a t) ∧ (∀ s a, ∑ t, p s a t = 1)

noncomputable def stateLaw {S A : Type} [Fintype S] [Fintype A]
    (p : S → A → S → ℝ) (π : S → A → ℝ) (ρ : S → ℝ) : ℕ → S → ℝ
  | 0 => ρ
  | n + 1 => fun t => ∑ s, stateLaw p π ρ n s * (∑ a, π s a * p s a t)

noncomputable def returnValue {S A : Type} [Fintype S] [Fintype A]
    (p : S → A → S → ℝ) (r π : S → A → ℝ) (ρ : S → ℝ) (γ : ℝ) : ℝ :=
  ∑' n : ℕ, γ ^ n * ∑ s, stateLaw p π ρ n s * (∑ a, π s a * r s a)

noncomputable def occupancy {S A : Type} [Fintype S] [Fintype A]
    (p : S → A → S → ℝ) (π : S → A → ℝ) (ρ : S → ℝ) (γ : ℝ) (s : S) : ℝ :=
  (1 - γ) * ∑' n : ℕ, γ ^ n * stateLaw p π ρ n s

def recorded {S A : Type} [DecidableEq S]
    (r : S → A → ℝ) (p : S → A → S → ℝ) (N : S → A → ℕ) : Prop :=
  (∀ s a, 0 < N s a) ∧
    ∃ rows : ∀ s a, Fin (N s a) → ℝ × S,
      (∀ s a, r s a = (∑ i, (rows s a i).1) / (N s a : ℝ)) ∧
      (∀ s a t, p s a t = (∑ i, if (rows s a i).2 = t then 1 else 0) / (N s a : ℝ))

noncomputable def errorBound {S A : Type} [Fintype S] [Fintype A]
    (p : S → A → S → ℝ) (π β : S → A → ℝ) (ρ : S → ℝ)
    (N : S → A → ℕ) (γ Cr Ct R : ℝ) : ℝ :=
  (Cr / (1 - γ) + γ * R * Ct / (1 - γ) ^ 2) *
    ∑ s, occupancy p π ρ γ s *
      (Real.sqrt (Fintype.card A) / Real.sqrt ((∑ a, N s a : ℕ) : ℝ) *
        Real.sqrt ((∑ a, π s a * (π s a / β s a - 1)) + 1))

noncomputable def expectedPenalty {S A : Type} [Fintype S] [Fintype A]
    (p : S → A → S → ℝ) (π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) : ℝ :=
  α / (1 - γ) * (∑ s, occupancy p π ρ γ s * (∑ a, π s a * (π s a / β s a - 1)))

noncomputable def penalizedValue {S A : Type} [Fintype S] [Fintype A]
    (p : S → A → S → ℝ) (r π β : S → A → ℝ) (ρ : S → ℝ) (γ α : ℝ) : ℝ :=
  returnValue p r π ρ γ - expectedPenalty p π β ρ γ α

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (p q : S → A → S → ℝ) (r rEmp β best : S → A → ℝ)
    (ρ : S → ℝ) (N : S → A → ℕ) (γ α Cr Ct R : ℝ),
    transitionLaw p → transitionLaw q →
    (∀ s, distribution (β s) ∧ distribution (best s)) →
    (∀ s a, 0 < β s a) → distribution ρ →
    (0 < γ ∧ γ < 1) → 0 < α → (0 ≤ Cr ∧ 0 ≤ Ct ∧ 0 ≤ R) →
    (∀ s a, |r s a| ≤ R) → recorded rEmp q N →
    (∀ s a, β s a * ((∑ b, N s b : ℕ) : ℝ) = (N s a : ℝ)) →
    (∀ s a, |rEmp s a - r s a| ≤ Cr / Real.sqrt (N s a : ℝ) ∧
      (∑ t, |q s a t - p s a t|) ≤ Ct / Real.sqrt (N s a : ℝ)) →
    (∀ π : S → A → ℝ, (∀ s, distribution (π s)) →
      penalizedValue q rEmp π β ρ γ α ≤ penalizedValue q rEmp best β ρ γ α) →
    returnValue p r β ρ γ - 2 * errorBound q best β ρ N γ Cr Ct R +
      expectedPenalty q best β ρ γ α ≤ returnValue p r best ρ γ

end Audit.A3760s7
