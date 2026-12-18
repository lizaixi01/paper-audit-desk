import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6050s1

/-- Section 1.1 of arXiv:math/0509024v4:
If G is a cyclic group of order 2n + 1 and g is any generator of G,
then g^n cannot be expressed as a product of length less than n on {g, g⁻¹}. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) (G : Type) [Group G] [Fintype G],
    IsCyclic G →
    Fintype.card G = 2 * n + 1 →
    ∀ (g : G),
      Subgroup.zpowers g = ⊤ →
      ¬ ∃ (L : List G), L.length < n ∧ (∀ x ∈ L, x = g ∨ x = g⁻¹) ∧ L.prod = g ^ n

end Audit.A6050s1
