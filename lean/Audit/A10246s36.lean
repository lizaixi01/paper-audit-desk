import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s36

open Classical in
noncomputable def proj (x : ℝ) (S : Set ℝ) : ℝ :=
  if h : ∃ y ∈ S, ∀ z ∈ S, dist y x ≤ dist z x then Classical.choose h else 0

def claim_1 : Prop :=
  ∀ x a b : ℝ, a ≤ b → proj x (Set.Icc a b) = max a (min b x)

end Audit.A10246s36
