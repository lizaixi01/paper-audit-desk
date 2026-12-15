import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3064s26

open Complex

noncomputable def negativeEulerPoly (n l : ℕ) (x z : ℂ) : ℂ :=
  iteratedDeriv n (fun t : ℂ => ((z * exp t + 1) / 2) ^ l * exp (t * x)) 0

noncomputable def yTwo (n k : ℕ) (z : ℂ) : ℂ :=
  iteratedDeriv n
    (fun t : ℂ => (z * exp t + z⁻¹ * exp (-t) + 2) ^ k / (2 * k).factorial) 0

noncomputable def claim_1 : Prop :=
  ∀ (n k : ℕ) (z : ℂ), z ≠ 0 →
    yTwo n k z =
      (-1 : ℂ) ^ n * (2 : ℂ) ^ (n + k) / (2 * k).factorial *
        ∑ l ∈ Finset.range (k + 1),
          (Nat.choose k l : ℂ) * (z⁻¹) ^ l *
            negativeEulerPoly n l (-(l : ℂ) / 2) (z ^ 2)

end Audit.A3064s26
