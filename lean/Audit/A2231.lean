import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2231

def pathZero (_ : ℚ) : ℚ := 1
def pathOne (x : ℚ) := x
def asWritten (x : ℚ) :=
  (pathZero x*pathZero x + 2*(pathZero x*pathZero x))/pathOne x

def claim_1 : Prop := ∀ x : ℚ, x≠0 → asWritten x = 1/x

def claim_2 : Prop := pathZero 1/pathOne 1=1

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have bad := h 1 (by norm_num)
  norm_num [asWritten,pathZero,pathOne] at bad

theorem prove_claim_2 : claim_2 := by norm_num [claim_2,pathZero,pathOne]

end Audit.A2231
