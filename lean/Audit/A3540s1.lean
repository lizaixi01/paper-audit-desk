import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s1

noncomputable def feasibleRegion : Set ℝ := Set.Icc (-1 / 2) (1 / 2)

noncomputable def optimalValue (c : ℝ) : ℝ :=
  sInf ((fun w : ℝ => c * w) '' feasibleRegion)

noncomputable def optimalSolutions (c : ℝ) : Set ℝ :=
  {w | w ∈ feasibleRegion ∧ c * w = optimalValue c}

noncomputable def spoLoss (prediction trueCost : ℝ) : ℝ :=
  sSup ((fun w : ℝ => trueCost * w) '' optimalSolutions prediction) -
    optimalValue trueCost

def claim_1 : Prop :=
  ∀ (prediction trueCost : ℝ),
    trueCost = 1 ∨ trueCost = -1 →
      spoLoss prediction trueCost =
        (if (if prediction > 0 then 1 else if prediction < 0 then -1 else 0 : ℤ) = trueCost then 1 else 0)

end Audit.A3540s1
