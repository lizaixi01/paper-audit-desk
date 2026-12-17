import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1688s1

open scoped BigOperators

def firstNegativeEuler (n k : ℕ) : ℚ :=
  ((2 : ℚ) ^ k)⁻¹ * ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℚ) * (j : ℚ) ^ n

def claim_1 : Prop :=
  List.ofFn (fun k : Fin 8 => firstNegativeEuler 0 k.val) =
    [0, 1 / 2, 3 / 4, 7 / 8, 15 / 16, 33 / 32, 33 / 64, 81 / 64]

end Audit.A1688s1
