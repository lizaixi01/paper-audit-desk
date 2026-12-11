import Mathlib

set_option autoImplicit false

namespace Audit.A2214s1

def generated581112 : Set ℤ :=
  {z | ∃ a b c d : ℕ, z = 5 * (a : ℤ) + 8 * (b : ℤ) + 11 * (c : ℤ) + 12 * (d : ℤ)}

def aperySet (H : Set ℤ) (n : ℤ) : Set ℤ :=
  {h | h ∈ H ∧ h - n ∉ H}

def claim_1 : Prop :=
  aperySet generated581112 5 = {0, 8, 11, 12, 16}

end Audit.A2214s1
