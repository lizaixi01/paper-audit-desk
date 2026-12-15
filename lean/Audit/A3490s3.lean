import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s3

def claim_1 : Prop :=
  ∀ (S T : Type) [Finite S] [Finite T] (ρ : S → T),
    let P := {p : S × S | ρ p.1 = ρ p.2}
    (Nat.card S : ℚ) ^ 2 / Nat.card T ≤ Nat.card P

end Audit.A3490s3
