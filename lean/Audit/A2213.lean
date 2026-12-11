import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A2213

def listedCompletion (ps : List ℕ) : ℕ :=
  (ps.zipIdx.map (fun (p,k) => (k+1)*(1+p))).sum

def printedCompletion (ps : List ℕ) : ℕ :=
  ps.length*(ps.length+1)/2+ps.sum

def claim_1 : Prop := ∀ ps : List ℕ, ps.Pairwise (· ≥ ·) →
  listedCompletion ps = printedCompletion ps

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have htwo := h [2,1] (by decide)
  exact (by decide +kernel : listedCompletion [2,1] ≠ printedCompletion [2,1]) htwo

end Audit.A2213
