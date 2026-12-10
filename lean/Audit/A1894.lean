import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1894

def armEnergy (n : Nat) (f : Nat → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (f (i+1)-f i)^2

def exampleEnergy (h : Nat) (f g b : Nat → ℝ) : ℝ :=
  armEnergy h f + armEnergy h g + armEnergy 2 b

def boundaryMass (h : Nat) (f g b : Nat → ℝ) : ℝ :=
  (f h)^2+(g h)^2+(b 2)^2

def claim_1 : Prop :=
  ∀ h : Nat, 2 ≤ h →
  (∀ f g b : Nat → ℝ, f 0 = g 0 → f 0 = b 0 → f h+g h+b 2 = 0 →
    boundaryMass h f g b ≤ (h:ℝ)*exampleEnergy h f g b) ∧
  (∃ f g b : Nat → ℝ, f 0 = g 0 ∧ f 0 = b 0 ∧ f h+g h+b 2 = 0 ∧
    0 < boundaryMass h f g b ∧
    boundaryMass h f g b = (h:ℝ)*exampleEnergy h f g b)

end Audit.A1894
