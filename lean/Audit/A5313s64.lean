import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5313s64

-- Proposition 3.2(i), case N_C(y)=1, the strict endpoint inequality asserted
-- in the argument for all epsilon in [0,1).
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ epsilon : ℝ, epsilon ∈ Set.Ico 0 1 → 1 - epsilon < 1

end Audit.A5313s64
