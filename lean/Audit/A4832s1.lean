import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s1

noncomputable def orderSum (G : Type) [Group G] [Fintype G] : ℚ :=
  ∑ x : G, 1 / (orderOf x : ℚ)

noncomputable def cyclicSum (n : ℕ) [NeZero n] : ℚ :=
  orderSum (Multiplicative (ZMod n))

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (n : ℕ) [NeZero n], Fintype.card G = n →
    cyclicSum n ≤ orderSum G ∧
      (orderSum G = cyclicSum n ↔ Nonempty (G ≃* Multiplicative (ZMod n)))

end Audit.A4832s1
