import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s19

noncomputable def mass (G : Type) [Group G] [Fintype G] : ℝ :=
  ∑ x : G, 1 / (orderOf x : ℝ)

/-- Here q is prime and t is the exponent of 2 in the order q squared. -/
def claim_1 : Prop :=
  ∀ (q : ℕ) [NeZero q], Nat.Prime q →
    ∀ t l : ℕ, q ^ 2 = 2 ^ t * l → Nat.Coprime 2 l →
      let a := mass (Multiplicative (ZMod (q ^ 2)))
      let b := mass (Multiplicative (ZMod q) × Multiplicative (ZMod q))
      a = 1 + 2 * ((q : ℝ) - 1) / (q : ℝ) ∧
      b = 1 + ((q : ℝ) ^ 2 - 1) / (q : ℝ) ∧
      a ≤ ((2 + (t : ℝ)) / (3 + (t : ℝ))) * b

end Audit.A4832s19
