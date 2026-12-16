import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s11

noncomputable def massCyclic (n : ℕ) [NeZero n] : ℝ :=
  ∑ x : Multiplicative (ZMod n), 1 / (orderOf x : ℝ)

/-- Lemma 3.1. The list of prime divisors is nonempty. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 1 < n →
    ∀ t l : ℕ, n = 2 ^ t * l → Nat.Coprime 2 l →
      massCyclic n < ((2 + (t : ℝ)) / (3 + (t : ℝ))) * Real.sqrt (n : ℝ)

end Audit.A4832s11
