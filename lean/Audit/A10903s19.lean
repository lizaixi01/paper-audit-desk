import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10903s19

open scoped Classical

-- [REPAIR] Line 1057 swaps the two sets and complements them. The gloss at
-- 1058, algorithm (390–392) and retained sets (902–913) all keep low degrees.
def retainedEdges {m n : ℕ} (E : Finset (Fin m × Fin n)) : Finset (Fin m × Fin n) :=
  E.filter fun ij =>
    m * (E.filter fun uv => uv.1 = ij.1).card ≤ 2 * E.card ∧
    n * (E.filter fun uv => uv.2 = ij.2).card ≤ 2 * E.card

def hasDiscrepancy {m n : ℕ} (ξ₁ ξ₂ : ℝ) (E : Finset (Fin m × Fin n)) : Prop :=
  let r := Real.sqrt ((m : ℝ) / n)
  ∀ (A : Finset (Fin m)) (B : Finset (Fin n)),
    let e : ℝ := ((retainedEdges E).filter fun ij => ij.1 ∈ A ∧ ij.2 ∈ B).card
    let μ := (A.card : ℝ) * B.card * E.card / ((m : ℝ) * n)
    let s := max ((A.card : ℝ) / r) ((B.card : ℝ) * r)
    -- [REPAIR] Empty rectangles and empty samples have e = μ = 0.
    -- Use e ≤ ξ₁ μ there, avoiding 0/0. Only positive edge counts need log.
    e ≤ ξ₁ * μ ∨
      (0 < e ∧ e * Real.log (e / μ) ≤ ξ₂ * s * Real.log (Real.sqrt ((m : ℝ) * n) / s))

-- Condition on the original sample size k (323–324, 703–705, 2534–2535).
-- The same constants must work for all sizes at a fixed ratio (2532, 2703).
def claim_1 : Prop :=
  ∃ ξ₁ ξ₂ : ℝ → ℝ, ∀ m n : ℕ, 0 < n → n ≤ m →
    let α := (m : ℝ) / n
    0 < ξ₁ α ∧ 0 < ξ₂ α ∧
    ∀ k : ℕ, k ≤ m * n →
      let samples := Finset.powersetCard k (Finset.univ : Finset (Fin m × Fin n))
      ((samples.filter (hasDiscrepancy (ξ₁ α) (ξ₂ α))).card : ℝ) / samples.card ≥
        1 - 1 / (2 * (n : ℝ) ^ 3)

end Audit.A10903s19
