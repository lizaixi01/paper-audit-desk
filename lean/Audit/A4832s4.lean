import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s4

noncomputable def sumInvOrder (G : Type) [Group G] : ℝ :=
  ∑ᶠ a : G, (1 : ℝ) / (orderOf a : ℝ)

abbrev CyclicGroup (n : ℕ) := Multiplicative (ZMod n)

-- The second equality and consequence, on the integer-exponent domain.
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ t l : ℕ, Odd l → 1 ≤ t →
    sumInvOrder (CyclicGroup (2 * l) × CyclicGroup (2 ^ (t - 1))) =
      (3 + (t : ℝ)) / 2 * sumInvOrder (CyclicGroup l) ∧
    sumInvOrder (CyclicGroup (2 * l) × CyclicGroup (2 ^ (t - 1))) =
      (3 + (t : ℝ)) / (2 + (t : ℝ)) * sumInvOrder (CyclicGroup (2 ^ t * l))

end Audit.A4832s4
