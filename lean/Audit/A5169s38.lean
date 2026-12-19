import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s38

-- The real indices in Example 3.2, with x₄ the first unit.
def indexZone (t : ℝ) : Prop := t ∈ Set.Icc (0:ℝ) 3 ∨ t=4
def readF (i : ℝ) := i - 4

def claim_1 : Prop :=
  (∀ i ∈ Set.Icc (0:ℝ) 3, readF i ∈ Set.Icc (-4:ℝ) (-1)) ∧
  ∀ i j, indexZone i → indexZone j →
    readF i + readF j < readF 0 ∨ readF i + readF j ∈ Set.Icc (-4:ℝ) (-2)

end Audit.A5169s38
