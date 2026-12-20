import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A7296s11

open PowerSeries

noncomputable def apostolEulerNeg (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n ((C (2⁻¹ : ℂ) * (C l * exp ℂ + 1)) ^ k)

noncomputable def yOne (n k : ℕ) (l : ℂ) : ℂ :=
  (n.factorial : ℂ) * coeff n (C (k.factorial : ℂ)⁻¹ * (C l * exp ℂ + 1)^k)

def claim_1 : Prop :=
  ∀ n k : ℕ, ∀ l : ℂ, apostolEulerNeg n k l =
    (k.factorial : ℂ) * (2 : ℂ)^(-(k : ℤ)) * yOne n k l

end Audit.A7296s11
