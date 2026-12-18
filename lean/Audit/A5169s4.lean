import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s4

def summandIn (S : Set EReal) (a x : EReal) : Prop :=
  a ∈ S ∧ x ∈ S ∧ a ≠ 0 ∧ x ≠ 0 ∧
    ∃ b ∈ S, x = a + b ∧ 0 < a * b

-- Remark 2.1 with Definition 2.5 as printed.
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ S : Set EReal, 0 ∈ S → ∀ x ∈ S, x ≠ 0 → summandIn S x x

end Audit.A5169s4
