import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11132s3

open Finset

def dayLaw (p : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ HasSum p 1

noncomputable def skiCost (B x : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range x, ((B:ℝ) + i) * p i) + (x:ℝ) * ∑' i, p (i+x)

def robustAt (B : ℕ) (γ : ℝ) (p : ℕ → ℝ) (x : ℕ) : Prop :=
  skiCost B x p ≤ γ * (min B x : ℕ)

def consistentAt (B y : ℕ) (β : ℝ) (p : ℕ → ℝ) : Prop :=
  skiCost B y p ≤ β * (min B y : ℕ)

def claim_1 : Prop :=
  ∀ B y : ℕ, 0 < B → 2*B - 1 ≤ y →
    ∀ β γ : ℝ, β < γ → ∀ p : ℕ → ℝ,
    dayLaw p → (∀ i : ℕ, y ≤ i → p i = 0) → consistentAt B y β p →
    (∀ x : ℕ, 0 < x → x < B → robustAt B γ p x) →
    ∀ x : ℕ, B ≤ x → robustAt B γ p x

end Audit.A11132s3
