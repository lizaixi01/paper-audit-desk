import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s2

noncomputable def mass (G : Type*) [Group G] [Fintype G] : ℝ :=
  ∑ a : G, (1 : ℝ) / (orderOf a : ℝ)

/-- Theorem 1.2. The exponent t includes zero for odd orders. -/
def claim_1 : Prop :=
  ∀ (G : Type*) [CommGroup G] [Fintype G] (n : ℕ) [NeZero n] (t l : ℕ),
    Fintype.card G = n → n = 2 ^ t * l → Nat.Coprime 2 l →
    ¬ IsCyclic G →
    mass G ≥ ((3 + (t : ℝ)) / (2 + (t : ℝ))) * mass (Multiplicative (ZMod n))

end Audit.A4832s2
