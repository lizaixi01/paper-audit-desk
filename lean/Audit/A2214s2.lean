import Mathlib

set_option autoImplicit false

namespace Audit.A2214s2

def Hnum : Set ℤ :=
  {z | ∃ a b c d : ℕ, z = 5 * (a : ℤ) + 8 * (b : ℤ) + 11 * (c : ℤ) + 12 * (d : ℤ)}

def PFnum : Set ℤ :=
  {x | x ∉ Hnum ∧ ∀ h : ℤ, h ∈ Hnum → h ≠ 0 → x + h ∈ Hnum}

def claim_1 : Prop :=
  PFnum = {6, 7, 11}

end Audit.A2214s2
