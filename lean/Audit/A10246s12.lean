import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s12

def isProbDist {α : Type} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧ (∑ x, p x) = 1

noncomputable def stateDist {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (μ : S → ℝ) (π : S → A → ℝ) : ℕ → S → ℝ
  | 0 => μ
  | t + 1 =>
    let prev := stateDist P μ π t
    fun s' => ∑ s, ((∑ a, P s a s' * π s a) * prev s)

noncomputable def discountedStateDist {S A : Type} [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ) (π : S → A → ℝ) (s : S) : ℝ :=
  (1 - γ) * tsum (fun t : ℕ => γ ^ t * stateDist P μ π t s)

noncomputable def tvDiv {A : Type} [Fintype A] (p q : A → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (∑ a, abs (p a - q a))

open Classical in
noncomputable def klDiv {A : Type} [Fintype A] (p q : A → ℝ) : ENNReal :=
  if ∀ a, p a ≠ 0 → q a ≠ 0 then
    ENNReal.ofReal (∑ a, (if p a = 0 then 0 else p a * Real.log (p a / q a)))
  else
    ⊤

open Classical in
noncomputable def ennrealSqrt (x : ENNReal) : ENNReal :=
  if x = ⊤ then ⊤ else ENNReal.ofReal (Real.sqrt x.toReal)

noncomputable def expectedVal {S : Type} [Fintype S] (d : S → ℝ) (f : S → ENNReal) : ENNReal :=
  ∑ s, (ENNReal.ofReal (d s) * f s)

def claim_1 : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A]
    (P : S → A → S → ℝ) (μ : S → ℝ) (γ : ℝ) (π π' : S → A → ℝ),
    (∀ s a, isProbDist (P s a)) →
    isProbDist μ →
    0 ≤ γ →
    γ < 1 →
    (∀ s, isProbDist (π s)) →
    (∀ s, isProbDist (π' s)) →
    let dπ := discountedStateDist P μ γ π
    expectedVal dπ (fun s => ENNReal.ofReal (tvDiv (π' s) (π s)))
      ≤ expectedVal dπ (fun s => ennrealSqrt (ENNReal.ofReal (1 / 2) * klDiv (π' s) (π s))) ∧
    expectedVal dπ (fun s => ennrealSqrt (ENNReal.ofReal (1 / 2) * klDiv (π' s) (π s)))
      ≤ ennrealSqrt (ENNReal.ofReal (1 / 2) * expectedVal dπ (fun s => klDiv (π' s) (π s)))

end Audit.A10246s12
