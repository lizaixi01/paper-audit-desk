import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s14

noncomputable def m (G : Type) [Group G] [Fintype G] : ℝ :=
  ∑ x : G, (1 : ℝ) / orderOf x

/-- Lemma 3.4. Both extreme primes may coincide. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (p q : ℕ), 1 < n →
    Nat.Prime p → p ∣ n → Nat.Prime q → q ∣ n →
    (∀ r : ℕ, Nat.Prime r → r ∣ n → q ≤ r ∧ r ≤ p) →
    m (Multiplicative (ZMod n)) ≥ ((q : ℝ) - 1) / p

end Audit.A4832s14
