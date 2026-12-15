import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2883s2

def paperBinomial (n k : Int) : ℚ :=
  if 0 ≤ k then
    (∏ t ∈ Finset.range k.toNat, ((n - (t : Int) : Int) : ℚ)) /
      (k.toNat.factorial : ℚ)
  else 0

def claim_1 : Prop :=
  ∀ n k : Int,
    paperBinomial n k =
      paperBinomial (n - 1) k + paperBinomial (n - 1) (k - 1)

end Audit.A2883s2
