import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8819

open scoped BigOperators

noncomputable def entropy {A : Type} [Fintype A] (P : A → ℝ) : ℝ :=
  - ∑ a, P a * Real.logb 2 (P a)

noncomputable def klDiv {X : Type} [Fintype X] (Q P : X → ℝ) : ℝ :=
  ∑ x, Q x * Real.logb 2 (Q x / P x)

def IsProb {A : Type} [Fintype A] (P : A → ℝ) : Prop :=
  (∀ a, 0 ≤ P a) ∧ ∑ a, P a = 1

noncomputable def pushProb {A : Type} [Fintype A] [DecidableEq A] (m n : ℕ)
    (f : (Fin m → Bool) → (Fin n → A)) (y : Fin n → A) : ℝ :=
  ((Finset.univ.filter (fun x : Fin m → Bool => f x = y)).card : ℝ) / (2 : ℝ) ^ m

noncomputable def prodProb {A : Type} [Fintype A] (P : A → ℝ) (n : ℕ) (y : Fin n → A) : ℝ :=
  ∏ i : Fin n, P (y i)

def claim_1 : Prop :=
  ∃ beta : ℝ → ℝ,
    (∀ α : ℝ, 0 < α → 0 < beta α) ∧
    Filter.Tendsto beta (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
    ∀ (α : ℝ), 0 < α →
      ∀ (m n : ℕ) (A : Type) [Fintype A] [DecidableEq A] (P : A → ℝ)
        (f : (Fin m → Bool) → (Fin n → A)),
        IsProb P → 0 < n → Function.Injective f →
        (∀ y : Fin n → A, prodProb P n y = 0 → pushProb m n f y = 0) →
        (1 / (n : ℝ)) * klDiv (pushProb m n f) (prodProb P n) ≤ α →
        (m : ℝ) / (n : ℝ) ≤ entropy P + beta α

end Audit.A8819
