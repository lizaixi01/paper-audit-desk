import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Totient

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s12

noncomputable def m (G : Type) [Group G] [Fintype G] : ℝ :=
  ∑ x : G, (1 : ℝ) / orderOf x

/-- Lemma 3.2. The list of distinct prime divisors is used only through its largest member. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (p : ℕ), 1 < n →
    Nat.Prime p → p ∣ n → (∀ r : ℕ, Nat.Prime r → r ∣ n → r ≤ p) →
    1 / (p : ℝ) < m (Multiplicative (ZMod n)) ∧
    m (Multiplicative (ZMod n)) > (Nat.totient n : ℝ) / n

end Audit.A4832s12
