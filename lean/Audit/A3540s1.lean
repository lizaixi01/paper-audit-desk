import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s1

noncomputable def spoFeasibleRegion : Set ℝ := Set.Icc (-1 / 2) (1 / 2)

noncomputable def spoOptimalValue (c : ℝ) : ℝ :=
  sInf ((fun w => c * w) '' spoFeasibleRegion)

noncomputable def spoOptimalSet (c : ℝ) : Set ℝ :=
  {w | w ∈ spoFeasibleRegion ∧ c * w = spoOptimalValue c}

noncomputable def ellSPO (chat c : ℝ) : ℝ :=
  sSup ((fun w => c * w) '' spoOptimalSet chat) - spoOptimalValue c

noncomputable def sgnFn (x : ℝ) : ℝ :=
  if x < 0 then -1 else if 0 < x then 1 else 0

noncomputable def indicatorFn (P : Prop) [Decidable P] : ℝ :=
  if P then 1 else 0

def claim_1 : Prop :=
  ∀ chat : ℝ, ∀ c : ℝ, c ∈ ({-1, 1} : Set ℝ) →
    ellSPO chat c = indicatorFn (sgnFn chat = c)

end Audit.A3540s1
