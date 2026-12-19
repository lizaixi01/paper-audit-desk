import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5313s69

noncomputable def reichenbach (x y : ℝ) := 1-x+x*y

noncomputable def fromImplication (x : ℝ) : ℝ :=
  if x = 0 then 1 else
    sSup (insert (0:ℝ) {t ∈ Set.Icc (0:ℝ) 1 | x < reichenbach t 0})

noncomputable def fromExample (x : ℝ) : ℝ :=
  if x = 0 then 1 else (1-x)/2

def claim_1 : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1,
    reichenbach (fromImplication x) y = reichenbach (fromExample x) y

end Audit.A5313s69
