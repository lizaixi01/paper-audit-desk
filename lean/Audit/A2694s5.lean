import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2694s5

def unitCube (d : ℕ) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  { y | ∀ i : Fin d, x i ≤ y i ∧ y i < x i + 1 }

def cubesDisjoint (d : ℕ) (x y : Fin d → ℝ) : Prop :=
  ∀ z : Fin d → ℝ, ¬ (z ∈ unitCube d x ∧ z ∈ unitCube d y)

def cubeTiling (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  (∀ x : Fin d → ℝ, x ∈ T →
    ∀ y : Fin d → ℝ, y ∈ T → x ≠ y → cubesDisjoint d x y) ∧
  (∀ z : Fin d → ℝ, ∃ x : Fin d → ℝ, x ∈ T ∧ z ∈ unitCube d x)

def cubesFaceshare (d : ℕ) (x y : Fin d → ℝ) : Prop :=
  cubesDisjoint d x y ∧
    ∃ i : Fin d,
      (x i = y i + 1 ∨ y i = x i + 1) ∧
      ∀ j : Fin d, j ≠ i → x j = y j

def faceshareFree (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  cubeTiling d T ∧
    ∀ x : Fin d → ℝ, x ∈ T →
      ∀ y : Fin d → ℝ, y ∈ T → x ≠ y → ¬ cubesFaceshare d x y

def periodic (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  ∀ t : Fin d → ℝ, t ∈ T →
    ∀ z : Fin d → ℤ,
      (fun i : Fin d => t i + 2 * (z i : ℝ)) ∈ T

def kellerTrueDimension (d : ℕ) : Prop :=
  ¬ ∃ T : Set (Fin d → ℝ), faceshareFree d T

def kellerTruePeriodic (d : ℕ) : Prop :=
  ¬ ∃ T : Set (Fin d → ℝ), faceshareFree d T ∧ periodic d T

def claim_1 : Prop :=
  ∀ d : ℕ, 1 ≤ d → kellerTruePeriodic d → kellerTrueDimension d

end Audit.A2694s5
