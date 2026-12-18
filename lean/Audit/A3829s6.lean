import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3829s6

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

noncomputable def eventMass {Ω : Type} [Fintype Ω] (prob : Ω → ℝ) (E : Set Ω) : ℝ := by
  classical
  exact ∑ ω ∈ Finset.univ.filter (· ∈ E), prob ω

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (Ω S A : Type) [Fintype Ω] [Fintype S] [Fintype A] [DecidableEq S] [Nonempty S] [Nonempty A]
    (prob : Ω → ℝ) (δ : ℝ) (E : Set Ω)
    (p : S → A → S → ℝ) (q : Ω → S → A → S → ℝ)
    (r : S → A → ℝ) (rEmp β best : Ω → S → A → ℝ)
    (ρ : S → ℝ) (N : Ω → S → A → ℕ) (γ α Cr Ct R : ℝ),
    distribution prob → 0 < δ → δ < 1 → 1 - δ ≤ eventMass prob E →
    transitionLaw p → (∀ ω, transitionLaw (q ω)) →
    (∀ ω s, distribution (β ω s)) → (∀ ω s a, 0 < β ω s a) → distribution ρ →
    (0 < γ ∧ γ < 1) → (0 < α ∧ 0 ≤ Cr ∧ 0 ≤ Ct ∧ 0 ≤ R) →
    (∀ s a, |r s a| ≤ R) →
    (∀ ω ∈ E, recorded (rEmp ω) (q ω) (N ω)) →
    (∀ ω ∈ E, ∀ s a, β ω s a * ((∑ b, N ω s b : ℕ) : ℝ) = (N ω s a : ℝ)) →
    (∀ ω ∈ E, ∀ s a, |rEmp ω s a - r s a| ≤ Cr / Real.sqrt (N ω s a : ℝ) ∧
      (∑ t, |q ω s a t - p s a t|) ≤ Ct / Real.sqrt (N ω s a : ℝ)) →
    (∀ ω ∈ E, (∀ s, distribution (best ω s)) ∧
      ∀ π : S → A → ℝ, (∀ s, distribution (π s)) →
        penalizedValue (q ω) (rEmp ω) π (β ω) ρ γ α ≤
        penalizedValue (q ω) (rEmp ω) (best ω) (β ω) ρ γ α) →
    ∀ ω ∈ E,
      let gain := returnValue (q ω) (rEmp ω) (best ω) ρ γ -
        returnValue (q ω) (rEmp ω) (β ω) ρ γ
      let ζ := 2 * errorBound (q ω) (best ω) (β ω) ρ (N ω) γ Cr Ct R - gain
      returnValue p r (β ω) ρ γ - ζ ≤ returnValue p r (best ω) ρ γ ∧
        expectedPenalty (q ω) (best ω) (β ω) ρ γ α ≤ gain

end Audit.A3829s6
