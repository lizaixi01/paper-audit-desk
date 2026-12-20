import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s5

open scoped BigOperators

def multiSq (d n : ℕ) : ℕ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (n+1)),
    if (∑ i, k i)=n then (n.factorial/∏ i, (k i).factorial)^2 else 0
def claim_1 : Prop :=
  ∀ n : ℕ, multiSq 5 n =
    ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n-a+1),
      (n.factorial/(a.factorial*b.factorial*(n-a-b).factorial))^2 *
      (2*a).choose a*(2*b).choose b

end Audit.A3420s5
