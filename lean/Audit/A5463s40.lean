import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5463s40

-- Columns FCA, RST and NRST. Rows numbered from zero in Table 2 order.
def yesRows : Fin 3 → Set (Fin 7) :=
  ![{4}, {2}, {0, 2, 3, 4}]

def claim_1 : Prop := ∀ i j : Fin 3, i ≠ j →
  ∃ r : Fin 7, r ∈ yesRows i ∧ r ∉ yesRows j

end Audit.A5463s40
