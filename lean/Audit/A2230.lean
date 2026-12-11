import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2230

def hubAction (leaves hub leaf : ℚ) := (leaves*hub+leaves*leaf)/2
def leafAction (hub leaf : ℚ) := (leaf+hub)/2
def printedStar (k : ℚ) := (3*k^2+1)/2

def claim_1 : Prop := ∀ k x y e : ℚ, 2≤k → x≠0 →
  hubAction (3*k^2+1) x y=e*x → leafAction x y=e*y → e≤printedStar k
def claim_2 : Prop := hubAction 13 13 1=7*13 ∧ leafAction 13 1=7*1

theorem prove_claim_2 : claim_2 := by norm_num [claim_2,hubAction,leafAction]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hhub : hubAction (3*(2:ℚ)^2+1) 13 1=7*13 := by norm_num [hubAction]
  have hleaf : leafAction 13 1=7*1 := prove_claim_2.2
  have bad := h 2 13 1 7 (by norm_num) (by norm_num) hhub hleaf
  norm_num [printedStar] at bad

end Audit.A2230
