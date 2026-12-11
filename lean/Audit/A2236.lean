import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs

set_option autoImplicit false

namespace Audit.A2236

open scoped BigOperators

def twiceTriangles : Matrix (Fin 6) (Fin 6) ℚ :=
  fun i j => if i≠j ∧ i.val/3=j.val/3 then 1 else 0

def step (x : Fin 6 → ℚ) : Fin 6 → ℚ := fun i => twiceTriangles.mulVec x i / 2
def firstUniform (i : Fin 6) : ℚ := if i.val<3 then 1/3 else 0
def squaredDeviation (x : Fin 6 → ℚ) : ℚ := ∑ i, (x i-1/6)^2

def claim_1 : Prop := squaredDeviation (step (step firstUniform)) ≤ ((1:ℚ)/2)^(2*2)

def claim_2 : Prop :=
  (∀ i j : Fin 6, (twiceTriangles*twiceTriangles) i j =
      twiceTriangles i j + (if i=j then 2 else 0)) ∧
  (∀ i : Fin 6, step firstUniform i = firstUniform i)

theorem refute_claim_1 : ¬ claim_1 := by unfold claim_1; decide +kernel
theorem prove_claim_2 : claim_2 := by unfold claim_2; decide +kernel

end Audit.A2236
