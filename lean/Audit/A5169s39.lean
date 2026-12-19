import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5169s39

def positiveIndex (x : ℝ) := x ∈ Set.Icc (5:ℝ) 7 ∨ x=4
def generator (x : ℝ) := x-4

def claim_1 : Prop :=
  (∀ i ∈ Set.Icc (5:ℝ) 7, generator i ∈ Set.Icc (1:ℝ) 3) ∧
  ∀ x y, positiveIndex x → positiveIndex y →
    min (generator x+generator y) (generator 7) ∈ Set.Icc (2:ℝ) 3

end Audit.A5169s39
