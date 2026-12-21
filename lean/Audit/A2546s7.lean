import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2546s7

def hasUnitDistColoring (d k : ℕ) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin d) → Fin k,
    ∀ x y : EuclideanSpace ℝ (Fin d), dist x y = 1 → c x ≠ c y

def claim_1 : Prop :=
  ∀ d gd : ℕ,
    IsLeast {k : ℕ | hasUnitDistColoring d k} gd →
    (1.2 : ℝ) ^ d ≤ (gd : ℝ)

end Audit.A2546s7
