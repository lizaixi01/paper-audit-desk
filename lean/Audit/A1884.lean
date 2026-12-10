import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Audit.A1884

abbrev WalkStep := Int × Int

def smallSteps (steps : List WalkStep) : Prop :=
  ∀ p ∈ steps, -1 ≤ p.1 ∧ p.1 ≤ 1 ∧ -1 ≤ p.2 ∧ p.2 ≤ 1

def jump (x y : ℚ) : List WalkStep → ℚ
  | [] => 0
  | (i,j)::rest => x^i*y^j+jump x y rest

def band (x : ℚ) (h : Int) : List WalkStep → ℚ
  | [] => 0
  | (i,j)::rest => (if j=h then x^i else 0)+band x h rest

def rotated (steps : List WalkStep) : List WalkStep :=
  steps.map fun (i,j) => (j,i)

def yInvolution (steps : List WalkStep) (x y : ℚ) : ℚ :=
  band x (-1) steps / (band x 1 steps * y)

def claim_1 : Prop :=
  ∀ (S : List WalkStep) (x y : ℚ), smallSteps S →
    (y ≠ 0 → band x (-1) S ≠ 0 → band x 1 S ≠ 0 →
       jump x (yInvolution S x y) S = jump x y S ∧
       yInvolution S x (yInvolution S x y) = y) ∧
    (x ≠ 0 → band y (-1) (rotated S) ≠ 0 → band y 1 (rotated S) ≠ 0 →
       jump (yInvolution (rotated S) y x) y S = jump x y S ∧
       yInvolution (rotated S) y (yInvolution (rotated S) y x) = x)

end Audit.A1884
