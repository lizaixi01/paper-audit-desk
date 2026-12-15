import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2495s6

def example_3_1_roots (m e : ℕ) : Finset (ZMod (3 ^ m)) :=
  Finset.univ.filter (fun x => (x + 1) ^ e + x ^ e + 1 = 0)

def claim_1 : Prop :=
  ∀ m h e : ℕ,
    m = 5 →
    h = m - 1 →
    h = 4 →
    e = (3 ^ (m - 1) - 1) / 2 + 3 ^ h + 1 →
    e = 122 →
    (example_3_1_roots m e).card = 122

end Audit.A2495s6
