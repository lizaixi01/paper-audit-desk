import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s15

noncomputable def m (G : Type) [Group G] [Fintype G] : ℝ :=
  ∑ x : G, (1 : ℝ) / orderOf x

/-- Corollary 4.1 as printed. The odd part is l, with no restriction t = 0. -/
def claim_1 : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] (n : ℕ) [NeZero n] (t l p : ℕ),
    ¬ IsCyclic G → Fintype.card G = n → n = 2 ^ t * l → Nat.gcd 2 l = 1 →
    Nat.Prime p → p ∣ n → (∀ r : ℕ, Nat.Prime r → r ∣ n → r ≤ p) →
    1 / ((p : ℝ) - 1) < m (Multiplicative (ZMod n)) / m G ∧
    m (Multiplicative (ZMod n)) / m G ≤ (2 + (t : ℝ)) / (3 + (t : ℝ))

end Audit.A4832s15
