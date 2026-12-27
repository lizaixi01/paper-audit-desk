import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2925s8

def UnitEquilateralTri (p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ‖p - q‖ = 1 ∧ ‖p - r‖ = 1 ∧ ‖q - r‖ = 1

def RedBlueBlueColoring
    (c : EuclideanSpace ℝ (Fin 2) → Bool)
    (p q r : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (c p = true ∧ c q = false ∧ c r = false) ∨
  (c q = true ∧ c p = false ∧ c r = false) ∨
  (c r = true ∧ c p = false ∧ c q = false)

def NoMonoEll3 (c : EuclideanSpace ℝ (Fin 2) → Bool) : Prop :=
  ∀ x u : EuclideanSpace ℝ (Fin 2),
    ‖u‖ = 1 →
      ¬ (c x = c (x + u) ∧ c (x + u) = c (x + u + u))

noncomputable def triCentroid
    (p q r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 3 : ℝ) • (p + q + r))

def claim_1 : Prop :=
  ∀ c : EuclideanSpace ℝ (Fin 2) → Bool,
    NoMonoEll3 c →
      ∀ p q r : EuclideanSpace ℝ (Fin 2),
        UnitEquilateralTri p q r →
          RedBlueBlueColoring c p q r →
            c (triCentroid p q r) = false

end Audit.A2925s8
