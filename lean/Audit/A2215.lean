import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2215

def bAtZero (r : Nat) : ℚ := 1^r

def stirlingOnDiagonal (_ : Nat) : Nat := 1

def printedAtZero (r : Nat) : ℚ :=
  1 * 1^0 * (stirlingOnDiagonal r : ℚ) / (r.choose r : ℚ) * 2^r

def claim_1 : Prop :=
  ∀ r : Nat, bAtZero r*(stirlingOnDiagonal 0 : ℚ)=printedAtZero r

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have h1 := h 1
  norm_num [bAtZero,stirlingOnDiagonal,printedAtZero,Nat.choose_self] at h1

end Audit.A2215
