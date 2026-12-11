import Mathlib.Data.Nat.Basic

set_option autoImplicit false

namespace Audit.A2405

def graphDegree (n : Nat) (edge : Nat → Nat → Bool) (i : Nat) : Nat :=
  ((List.range n).filter (edge i)).length

def starEdge (k a b : Nat) : Bool := a != b && decide (a < k ∨ b < k)

def secondZagreb (n k : Nat) : Nat :=
  ((List.range n).map fun i =>
    let d := graphDegree n (starEdge k) i
    d^d).prod

def claim_3 : Prop :=
  ∀ k n : Nat, 0 < k → k+1 ≤ n →
    secondZagreb n k = (n-k)^(k*(n-k))*k^(k*(n-k))

theorem refute_claim_3 : ¬ claim_3 := by
  intro printed
  exact (by decide +kernel : secondZagreb 4 2 ≠ (4-2)^(2*(4-2))*2^(2*(4-2)))
    (printed 2 4 (by decide) (by decide))

end Audit.A2405
