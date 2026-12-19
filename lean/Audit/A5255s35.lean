import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5255s35

noncomputable def quotientN (n i : ℕ) : ℝ := (i:ℝ)/n
def onGrid (n : ℕ) (x : ℝ) := ∃ i : ℕ, i ≤ n ∧ quotientN n i=x

def inBlock (x : ℝ) := x ∈ Set.Icc (0:ℝ) (1/3)

def claim_1 : Prop := ∀ n : ℕ, 1 ≤ n → ∀ x y : ℝ,
  onGrid n x → onGrid n y → inBlock x → inBlock y →
    ∃ z, onGrid n z ∧ inBlock z ∧ z=max 0 (x+y-1/3)

end Audit.A5255s35
