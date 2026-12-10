import Mathlib.Analysis.Convex.Hull
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1731

open scoped BigOperators

noncomputable def schubertBases {n k : Nat} (s : Fin k → Fin n) : Set (Fin n → ℝ) :=
  {x | ∃ t : Fin k → Fin n, StrictMono t ∧ (∀ j, t j ≤ s j) ∧
    ∀ i, x i = if ∃ j, t j = i then 1 else 0}

noncomputable def printedRegion {n k : Nat} (s : Fin k → Fin n) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = (k : ℝ) ∧
    ∀ j, (∑ i ∈ Finset.univ.filter (fun i => i ≤ s j), x i) ≥ (j.val : ℝ) + 1}

def claim_1 : Prop :=
  ∀ (n k : Nat) (s : Fin k → Fin n),
    StrictMono s → convexHull ℝ (schubertBases s) = printedRegion s

end Audit.A1731
