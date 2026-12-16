import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s17

noncomputable def massCyclic (n : ℕ) [NeZero n] : ℝ :=
  ∑ x : Multiplicative (ZMod n), 1 / (orderOf x : ℝ)

/-- Product and strict bound on page 3. The factors run over distinct primes. -/
def claim_1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 1 < n →
    let a := ∏ p ∈ n.primeFactors,
      (((p : ℝ) - 1) / (p : ℝ) * (n.factorization p : ℝ) + 1)
    massCyclic n = a ∧ a < ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)

end Audit.A4832s17
