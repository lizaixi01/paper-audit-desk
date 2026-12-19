import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5487s51

open Set
abbrev D := ENNReal
abbrev I := Set.Icc (0 : ℝ) 1
abbrev F := D → I

def distLaw (f : F) :=
  f 0 = 0 ∧ f ⊤ = 1 ∧ Monotone f ∧
  ∀ t ∈ Ioo (0 : D) ⊤, ContinuousWithinAt f (Iic t) t


-- At p=0 the displayed finite values are all zero. At infinity
-- impose the endpoint required by the definition of a d.d.f.
def claim_1 : Prop :=
  ∃ f : F, distLaw f ∧ ContinuousOn f (Ioi 0) ∧
    ∀ x : D, x < ⊤ → f x = 0

end Audit.A5487s51
