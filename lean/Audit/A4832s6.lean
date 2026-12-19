import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s6

noncomputable def orderSum (G : Type) [Group G] [Fintype G] : ℚ :=
  ∑ x : G, 1 / (orderOf x : ℚ)

noncomputable def cyclicSum (n : ℕ) [NeZero n] : ℚ :=
  orderSum (Multiplicative (ZMod n))

def greatestPrime (p n : ℕ) : Prop :=
  Nat.Prime p ∧ p ∣ n ∧ ∀ q : ℕ, Nat.Prime q → q ∣ n → q ≤ p

def claim_1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] (n : ℕ) [NeZero n] (p : ℕ),
    Fintype.card G = n → Odd n → ¬ IsCyclic G → greatestPrime p n →
    (1 / ((p : ℚ) - 1)) * orderSum G < cyclicSum n

end Audit.A4832s6
