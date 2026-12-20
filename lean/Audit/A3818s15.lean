import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3818s15

open scoped Matrix

def pauliWords (i : Fin 4) (b q : Fin 2) : ZMod 2 :=
  if (![5,9,6,10] i : ℕ).testBit (2*q.val+b.val) then 1 else 0
def claim_1 : Prop := LinearIndependent (ZMod 2) pauliWords ∧
  Submodule.span (ZMod 2) (Set.range pauliWords) = ⊤

end Audit.A3818s15
