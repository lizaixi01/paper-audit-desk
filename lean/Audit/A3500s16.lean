import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s16

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (q pa pb pac : ℝ), 0 ≤ pb → pb ≤ 1 → 0 ≤ pac → pac ≤ pa →
    pa ≤ pac + (1-pb) → q*pb = pac → |pac-pa| ≤ 1-pb

end Audit.A3500s16
