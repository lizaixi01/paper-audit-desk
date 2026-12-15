import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3370s8

noncomputable def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

noncomputable def orderedPartitionCount (n k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun f : Fin n → Fin k =>
    Function.Surjective f ∧
      ∀ i : Fin k, 2 ≤ (Finset.univ.filter fun t : Fin n => f t = i).card).card

noncomputable def partitionCount (n k : ℕ) : ℕ := by
  classical
  exact if k = 0 then (if n = 0 then 1 else 0)
    else orderedPartitionCount n k / k.factorial

noncomputable def oddDescendingProduct (n k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (2 * k - 1), (n - 1 - 2 * i)

def claim_1 : Prop :=
  ∀ (n k : ℕ) (l : ℝ), goldenRatio ≤ l →
    (partitionCount n k : ℝ) ≤
      l ^ n * (oddDescendingProduct n k : ℝ)

end Audit.A3370s8
