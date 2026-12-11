import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2229

def stopProbability (rootWeight : ℚ) := 1/(1+rootWeight)
def firstPrinted (rootWeight freeWeight : ℚ) :=
  rootWeight⁻¹ * (freeWeight / (1+rootWeight))

def claim_1 : Prop := ∀ rootWeight freeWeight : ℚ, 0<rootWeight → 0<freeWeight →
  stopProbability rootWeight=firstPrinted rootWeight freeWeight
def claim_2 : Prop := stopProbability 1=firstPrinted 1 1

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have bad:= h 1 2 (by norm_num) (by norm_num)
  norm_num [stopProbability,firstPrinted] at bad

theorem prove_claim_2 : claim_2 := by norm_num [claim_2,stopProbability,firstPrinted]

end Audit.A2229
