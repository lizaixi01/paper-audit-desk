import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5313s51

noncomputable def tableThreeRowThree (x y : ℝ) : ℝ :=
  if x ∈ Set.Icc 0 (1 / 2 : ℝ) then max (-2 * x + y + 1) 0 else 0

-- Table 3 in Remark 4.4, the row-three function on the stated unit square.
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ x y : ℝ, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 →
    tableThreeRowThree x y ∈ Set.Icc 0 1

end Audit.A5313s51
