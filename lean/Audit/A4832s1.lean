import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s1

noncomputable def mass (G : Type*) [Group G] [Fintype G] : ℝ :=
  ∑ a : G, (1 : ℝ) / (orderOf a : ℝ)

/-- Theorem 1.1 applies to all finite groups, including the trivial one. -/
def claim_1 : Prop :=
  ∀ (G : Type*) [Group G] [Fintype G] (n : ℕ) [NeZero n],
    Fintype.card G = n →
    mass G ≥ mass (Multiplicative (ZMod n)) ∧
    (mass G = mass (Multiplicative (ZMod n)) ↔
      Nonempty (G ≃* Multiplicative (ZMod n)))

end Audit.A4832s1
