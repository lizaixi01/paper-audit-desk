import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10905s15

open scoped BigOperators
abbrev Rows (d : ℕ) := Fin d → Fin d → ℝ
variable {d : ℕ}

noncomputable def cutoff (d : ℕ) : ℝ := ((10 * (d:ℝ)) ^ 6)⁻¹

def unitRows (U : Rows d) : Prop :=
  ∀ i : Fin d, (∑ k, (U i k)^2) = 1

noncomputable def psi (U : Rows d) (i k : Fin d) : ℝ :=
  ∑ j : Fin d, if j = i then 0 else
    (U j k)^2 - ∑ l : Fin d, (U i l)^2 * (U j l)^2

noncomputable def gradientLength (U : Rows d) : ℝ :=
  Real.sqrt (∑ i, ∑ k, (2 * U i k * psi U i k)^2)

def largeOverlap (U : Rows d) : Prop :=
  ∃ i j k : Fin d, cutoff d < |U i k| ∧ cutoff d < |U j k|

def unitTangent (U V : Rows d) : Prop :=
  (∀ i : Fin d, (∑ k, U i k * V i k) = 0) ∧ (∑ i, ∑ k, (V i k)^2) = 1

noncomputable def hessEntry (U : Rows d) (i k j l : Fin d) : ℝ :=
  if k = l then
    if i = j then 2 * psi U i k else 4 * U j k * U i k
  else 0

noncomputable def hessQuadratic (U V : Rows d) : ℝ :=
  ∑ i, ∑ k, ∑ j, ∑ l, V i k * hessEntry U i k j l * V j l

def claim_1 : Prop :=
  ∀ d : ℕ, 0 < d → ∀ U : Rows d, unitRows U →
    gradientLength U ≤ 2 * (cutoff d)^6 → largeOverlap U →
      ∃ V : Rows d, unitTangent U V ∧ hessQuadratic U V ≤ -((cutoff d)^4 / 4)

end Audit.A10905s15
