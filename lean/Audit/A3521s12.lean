import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s12

noncomputable def charValue (D : ℕ) [NeZero D] (k : Fin D) (a : ZMod D) : ℂ :=
  Complex.exp (((2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) * (a.val : ℂ)) / (D : ℂ))

def claim_1 : Prop :=
  ∀ (D : ℕ) [NeZero D], 3 ≤ D →
    ∀ a b c : ZMod D,
      (1 / (D : ℂ)) *
        (∑ k : Fin D,
          (charValue D k a * star (charValue D k b) +
            charValue D k b * star (charValue D k c) +
            charValue D k a * star (charValue D k c))) =
      if a = b ∧ b = c then (3 : ℂ)
      else if a = b ∨ a = c ∨ b = c then (1 : ℂ)
      else (0 : ℂ)

end Audit.A3521s12
