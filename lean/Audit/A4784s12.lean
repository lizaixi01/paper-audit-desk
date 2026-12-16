import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s12

/-- Intersection sizes divided by n. The unused row and column correspond
to P and P' of normalized size 1, with their common cell given by the slack. -/
def possible (c x y u v : ℝ) : Prop :=
  let t := (c - 1) / 2
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ u ∧ 0 ≤ v ∧
  x + y ≤ t ∧ u + v ≤ t ∧ x + u ≤ t ∧ y + v ≤ t ∧
  c - 2 ≤ x + y + u + v

def guaranteed (c b : ℝ) : Prop :=
  ∀ x y u v : ℝ, possible c x y u v →
    (b ≤ x ∧ b ≤ v) ∨ (b ≤ y ∧ b ≤ u)

/-- Sharp threshold in the two-partition argument, ignoring rounding as in the paper.
Here u and v stand for the normalized sizes of X' and Y'. -/
def claim_1 : Prop :=
  ∀ c : ℝ, 3 < c → guaranteed c ((c - 3) / 4) ∧
    ∀ b : ℝ, (c - 3) / 4 < b → ¬ guaranteed c b

end Audit.A4784s12
