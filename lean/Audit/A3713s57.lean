import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s57

def StrongStructureStatement (d r k : ℤ) : Prop :=
  d < r + 3

def claim_1 : Prop :=
  ∀ (k r d : ℤ), r ∣ k → StrongStructureStatement d r k → r < d + 3

end Audit.A3713s57
