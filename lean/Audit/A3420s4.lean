import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s4

open scoped BigOperators

def multiSq (d n : ℕ) : ℕ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (n+1)),
    if (∑ i, k i)=n then (n.factorial/∏ i, (k i).factorial)^2 else 0
def claim_1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ n : ℕ, multiSq d n =
    ∑ m ∈ Finset.range (n+1), (n.choose m)^2*multiSq (d-1) m

end Audit.A3420s4
