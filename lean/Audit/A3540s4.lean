import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3540s4

noncomputable def zStar (S : Set ℝ) (c : ℝ) : ℝ :=
  sInf ((fun w => c * w) '' S)

noncomputable def suppS (S : Set ℝ) (v : ℝ) : ℝ :=
  sSup ((fun w => v * w) '' S)

noncomputable def WStar (S : Set ℝ) (c : ℝ) : Set ℝ :=
  {w | w ∈ S ∧ c * w = zStar S c}

noncomputable def spoPlusLoss (S : Set ℝ) (wStar : ℝ → ℝ) (hatC c : ℝ) : ℝ :=
  suppS S (c - 2 * hatC) + 2 * hatC * wStar c - zStar S c

def claim_1 : Prop :=
  ∀ (wStar : ℝ → ℝ),
    (∀ c : ℝ, wStar c ∈ WStar (Set.Icc (-1 / 2) (1 / 2)) c) →
    ∀ (hatC c : ℝ),
      (c = -1 ∨ c = 1) →
      spoPlusLoss (Set.Icc (-1 / 2) (1 / 2)) wStar hatC c = max 0 (1 - 2 * c * hatC)

end Audit.A3540s4
