import Mathlib

set_option autoImplicit false

namespace Audit.A1718s2

def a12453 : ℕ × ℕ × ℕ × ℕ := (1, 2, 4, 53)

def CL12453 : ℚ := 1325 / 3132

def CD12453 : ℚ := 52 / 53

def c12453 : ℚ := CL12453 * CD12453 / 5000

def claim_1 : Prop :=
  a12453 = (1, 2, 4, 53) ∧
  2 * (7 - 2) = 10 ∧
  CL12453 = 1325 / 3132 ∧
  CD12453 = 52 / 53 ∧
  c12453 = 1 / 156600 ∧
  c12453 = CL12453 * CD12453 / 5000

end Audit.A1718s2
