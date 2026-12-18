import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s5

noncomputable def sumInvOrder (G : Type) [Group G] : ℝ :=
  ∑ᶠ a : G, (1 : ℝ) / (orderOf a : ℝ)

-- Existence conclusion immediately following Proposition 1.3.
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ t l : ℕ, Odd l →
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      Fintype.card G = 2 ^ t * l ∧
      sumInvOrder G = (3 + (t : ℝ)) / (2 + (t : ℝ)) *
        sumInvOrder (Multiplicative (ZMod (2 ^ t * l)))

end Audit.A4832s5
