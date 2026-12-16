import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s32

def gf9 : Type := ZMod 3 × ZMod 3
def mul9 (x y : gf9) : gf9 := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def gf81 : Type := gf9 × gf9 × gf9 × gf9

def claim_1 : Prop :=
  (Nat.gcd ((81 - 1) / (9 - 1)) 16 = 2) ∧
  (81 - 1) / 16 = 5 ∧
  (∃ (A : ℕ → ℕ),
    A 0 = 1 ∧ A 4 = 40 ∧ A 5 = 40 ∧
    (∀ i, i ≠ 0 ∧ i ≠ 4 ∧ i ≠ 5 → A i = 0) ∧
    (A 0 + A 1 + A 2 + A 3 + A 4 + A 5 = 81))

end Audit.A3443s32
