import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s11

def claim_1 : Prop :=
  ∀ n : ℕ,
    ((((Finset.univ : Finset (Fin n)).powerset).filter
        (fun s => 3 * s.card ≤ n)).card) =
      (Finset.range (n / 3 + 1)).sum (fun k => Nat.choose n k)

end Audit.A3521s11
