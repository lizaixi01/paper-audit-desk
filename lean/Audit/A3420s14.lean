import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s14

open scoped BigOperators

def sumThree (n : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (n+1), ∑ b ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
    if a+b+c = n then (n.factorial/(a.factorial*b.factorial*c.factorial))^2 else 0
open MeasureTheory
def claim_1 : Prop :=
  ∀ n : ℕ,
    (1/(2*Real.pi)^3) *
      (∫ x in (-Real.pi)..Real.pi, ∫ y in (-Real.pi)..Real.pi, ∫ z in (-Real.pi)..Real.pi,
        (2*(Real.cos x+Real.cos y+Real.cos z))^(2*n)) =
      ((2*n).choose n * sumThree n : ℕ) ∧
    (2*n).choose n * sumThree n =
       (2*n).choose n * ∑ j ∈ Finset.range (n+1), (n.choose j)^2*(2*j).choose j

end Audit.A3420s14
