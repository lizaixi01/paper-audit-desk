import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3489s18

def freeCorrelationValues (c Umin Umax : ℤ) (g : ℕ) : Set ℤ :=
  {x | ∃ t : ℕ, x = c + Umin + (t : ℤ) * (g : ℤ) ∧
    x ≤ c + Umax}

def claim_1 : Prop :=
  ∀ (c Umin Umax : ℤ) (g : ℕ),
    0 < g →
    Umin ≤ Umax →
    sInf ((fun x : ℤ => |x|) '' freeCorrelationValues c Umin Umax g) =
      if -c ≤ Umin then
        |c + Umin|
      else if -c ≥ Umax then
        |c + Umax|
      else
        |(-c - Umin) % (g : ℤ)|

end Audit.A3489s18
