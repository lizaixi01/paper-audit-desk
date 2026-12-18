import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3008s2

open Filter

def coefficients (n : ℕ) : Set (ℕ → ℝ) :=
  {a | (∀ k ≤ n, 0 ≤ a k) ∧ a 1 > a 0}

noncomputable def printedInf (n : ℕ) : ℝ :=
  sInf ((fun a : ℕ → ℝ =>
    ((∑ k ∈ Finset.range (n + 1), a k) - a 0) /
      (Real.sqrt (a 1) - Real.sqrt (a 0)) ^ 2) '' coefficients n)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ V : ℝ, Tendsto (fun k : ℕ => printedInf (k + 1)) atTop (nhds V) ∧
    34.468305 < V ∧ V < 34.4889920009

end Audit.A3008s2
