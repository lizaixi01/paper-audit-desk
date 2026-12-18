import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s27

/-- Sum of reciprocals of element orders in the cyclic group Z/nZ (for n > 0). -/
noncomputable def mCyclic (n : ℕ) [NeZero n] : ℝ :=
  ∑ a : ZMod n, (1 : ℝ) / (addOrderOf a : ℝ)

/-- Case (b) in the proof of Lemma 3.1 (p. 4) of arXiv:2404.07500v3:
For n = 2 l with l a positive odd integer, m(Z_l) < (2/3) * sqrt(l) and
m(Z_n) < (3/4) * sqrt(n). -/
def claim_1 : Prop :=
  ∀ (l : ℕ) [NeZero l], Odd l →
    mCyclic l < (2 / 3 : ℝ) * Real.sqrt (l : ℝ) ∧
    mCyclic (2 * l) < (3 / 4 : ℝ) * Real.sqrt ((2 * l : ℕ) : ℝ)

end Audit.A4832s27
