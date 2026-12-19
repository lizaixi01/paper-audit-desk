import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5255s31

noncomputable def quotientN (n i : ℕ) : ℝ := (i:ℝ)/n
def onGrid (n : ℕ) (x : ℝ) := ∃ i : ℕ, i ≤ n ∧ quotientN n i=x

noncomputable def lowerProduct (n : ℕ) (x y : ℝ) :=
  if x < 1 ∧ y < 1 then x*y/n else min x y

def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n →
  ∃ x y, onGrid n x ∧ onGrid n y ∧ ¬onGrid n (lowerProduct n x y)

end Audit.A5255s31
