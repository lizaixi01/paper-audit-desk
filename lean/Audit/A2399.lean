import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2399

def listedCompletion (ps : List ℝ) : ℝ :=
  (ps.zipIdx.map (fun (p,j) => ((j:ℝ)+1)*(1+p))).sum

noncomputable def printedCompletion (ps : List ℝ) : ℝ :=
  let n : ℝ := ps.length
  n*(n+1)/2 + ps.sum

def claim_1 : Prop :=
  ∀ ps : List ℝ, ps.Pairwise (· ≥ ·) → (∀ p ∈ ps, 0 ≤ p) →
    listedCompletion ps = printedCompletion ps

theorem refute_claim_1 : ¬ claim_1 := by
  intro printed
  have sorted : ([2,1] : List ℝ).Pairwise (· ≥ ·) := by norm_num
  have nonneg : ∀ p ∈ ([2,1] : List ℝ), 0 ≤ p := by
    intro p h
    simp at h
    rcases h with rfl | rfl <;> norm_num
  have result := printed [2,1] sorted nonneg
  norm_num [listedCompletion, printedCompletion, List.zipIdx] at result

end Audit.A2399
