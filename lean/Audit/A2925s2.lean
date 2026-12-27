import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2925s2

def IsMonochromaticThreeTermAP
    (c : EuclideanSpace ℝ (Fin 2) → Bool) (d : ℝ) : Prop :=
  ∃ (p v : EuclideanSpace ℝ (Fin 2)),
    ‖v‖ = d ∧ c p = c (p + v) ∧ c p = c (p + (v + v))

def claim_1 : Prop :=
  ∀ (c : EuclideanSpace ℝ (Fin 2) → Bool) (d : ℝ),
    0 < d → IsMonochromaticThreeTermAP c d

end Audit.A2925s2
