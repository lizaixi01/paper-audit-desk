import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11132s2

open Finset

def dayLaw (p : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ HasSum p 1

noncomputable def skiCost (B x : ℕ) (p : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range x, ((B:ℝ) + i) * p i) + (x:ℝ) * ∑' i, p (i+x)

def robustAt (B : ℕ) (γ : ℝ) (p : ℕ → ℝ) (x : ℕ) : Prop :=
  skiCost B x p ≤ γ * (min B x : ℕ)

def consistentAt (B y : ℕ) (β : ℝ) (p : ℕ → ℝ) : Prop :=
  skiCost B y p ≤ β * (min B y : ℕ)

def feasible (B y : ℕ) (β γ : ℝ) (p : ℕ → ℝ) : Prop :=
  dayLaw p ∧ consistentAt B y β p ∧ ∀ x : ℕ, 0 < x → robustAt B γ p x

def claim_1 : Prop :=
  ∀ B y : ℕ, 0 < B → 2*B - 1 ≤ y →
    ∀ β γ : ℝ, β < γ →
    (∃ p, feasible B y β γ p) →
    ∃ q, feasible B y β γ q ∧ ∀ i : ℕ, y ≤ i → q i = 0

end Audit.A11132s2
