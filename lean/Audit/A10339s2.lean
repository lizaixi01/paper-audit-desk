import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10339s2

-- Green and Tao, math/0703668v1, Proposition 3.2 (paper.tex, lines 395–402).
-- Relabel the finite index set as Fin n as in line 404. Each triple of
-- summands gives a sumset element by coordinatewise addition in ZMod 2.
-- Read r as a nonnegative integer, including zero, following the r-th
-- uncovered position and the discrete recurrence in lines 417–429.
-- The closed ball in lines 323–325 makes the displayed non-containment
-- strict, as in lines 406–408. We retain it even at r = 0, where three
-- full cubes refute it. The verbal restatement in line 401 is weaker.
-- Line 437's covering statement at the all-ones vector gives weight ≥ n - r,
-- and line 462 explicitly uses that weaker reading.
-- For the strict reading, rounding a real r ≥ 0 up to ⌈r⌉ only lowers the
-- required size threshold and preserves d < r iff d < ⌈r⌉ for integral
-- defect d = n - weight, so the integer statement covers real r as well.
-- [REPAIR] For r > n the radius n - r lies outside the defined range.
-- Extend the same weight test to negative radii (empty ball). Writing
-- n < weight + r avoids truncated subtraction without restricting r.
def claim_1 : Prop :=
  ∀ (n r : ℕ) (A B C : Finset (Fin n → ZMod 2)),
    (A.card : ℝ) * (B.card : ℝ) * (C.card : ℝ) ≥
      (Real.sqrt 5 + 2) ^ (-(r : ℤ)) * (2 : ℝ) ^ (3 * n) →
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C,
      n < (Finset.univ.filter (fun i : Fin n => a i + b i + c i = 1)).card + r

end Audit.A10339s2
