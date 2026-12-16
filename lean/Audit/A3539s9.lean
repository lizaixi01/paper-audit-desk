import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s9

def claim_1 : Prop :=
  ∀ (k : Type*) [Field k] [Fintype k] (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (a : kˣ),
    (Polynomial.X ^ m - Polynomial.C (a : k) ∣ Polynomial.X ^ n - 1) ↔ (m * orderOf a ∣ n)

end Audit.A3539s9
