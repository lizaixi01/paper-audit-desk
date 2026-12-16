import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorization.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s16

/-- Only positive moduli are used below, including each Sylow order. -/
noncomputable def massCyclic (n : ℕ) : ℝ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    ∑ x : Multiplicative (ZMod n), 1 / (orderOf x : ℝ)

/-- Each Sylow subgroup of a cyclic group has the cyclic type of its order. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 1 < n →
    massCyclic n = (∏ p ∈ n.primeFactors, massCyclic (p ^ n.factorization p)) ∧
    ∀ p ∈ n.primeFactors, massCyclic (p ^ n.factorization p) =
      ((p : ℝ) - 1) / (p : ℝ) * (n.factorization p : ℝ) + 1

end Audit.A4832s16
