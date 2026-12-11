import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2238

def seriesConditions (a b : ℚ) : Prop :=
  -a+1=0 ∧ -b+a+1/2=0
def higherCoefficient (a : ℚ) := a+a
def printedCoefficient (a b : ℚ) :=
  2*((1-2)/2)*(a/2+1/2*(2*b))

def claim_1 : Prop := ∀ a b : ℚ, seriesConditions a b →
  higherCoefficient a=printedCoefficient a b
def claim_2 : Prop := ∀ a b : ℚ, seriesConditions a b →
  higherCoefficient a=2 ∧ printedCoefficient a b = -2

theorem prove_claim_2 : claim_2 := by
  intro a b h
  have ha : a=1 := by linarith [h.1]
  have hb : b=3/2 := by linarith [h.2]
  norm_num [higherCoefficient,printedCoefficient,ha,hb]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have bad := h 1 (3/2) ⟨by norm_num,by norm_num⟩
  norm_num [higherCoefficient,printedCoefficient] at bad

end Audit.A2238
