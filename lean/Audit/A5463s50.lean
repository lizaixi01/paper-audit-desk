import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5463s50

-- Negation associated to the product t-norm.
noncomputable def negP (z : ℝ) : ℝ := if z = 0 then 1 else 0

-- A subcontext on x must have its x entry. With the sole property
-- retained, the set of possible existential images must be unchanged.
def claim_1 : Prop := ∀ a : ℝ, 0 < a → a < 1 →
  negP a = negP 0 ∧
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ Set.Icc (0:ℝ) 1,
    max (u * negP 0) (v * negP a) = z * negP a

end Audit.A5463s50
