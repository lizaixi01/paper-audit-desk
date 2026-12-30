import Audit.A10905
import Audit.A10905s1
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11081

open Audit.A10905 Audit.A10905s1

private theorem rowCondition {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    A * A.transpose = 1 ↔ ∀ i j, ∑ a, A i a * A j a = deltaEntry i j := by
  constructor
  · intro h i j
    have := congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => B i j) h
    simpa [Matrix.mul_apply,Matrix.one_apply,deltaEntry] using this
  · intro h
    ext i j
    simpa [Matrix.mul_apply,Matrix.one_apply,deltaEntry] using h i j

private theorem sameZ {d : ℕ} (i j k l : Fin d) :
    pairingTensor i j k l = auxiliary i j k l := by
  have e (a b c f : Fin d) : (if a = b ∧ c = f then (1:ℝ) else 0) =
      deltaEntry a b * deltaEntry c f := by
    by_cases ha : a = b <;> simp [ha,deltaEntry]
  rw [pairingTensor,auxiliary,e,e,e]

private theorem cubeSize (d : ℕ) : (Fintype.card (Fin d → Bool) : ℝ) = (2 : ℝ)^d := by
  simp [Fintype.card_fun]

theorem solution : Audit.A10905.claim_1 ↔ Audit.A10905s1.claim_1 := by
  constructor
  · intro h d _ A hA i j k l
    have he := h d A ((rowCondition A).mpr hA) i j k l
    simp only [sameZ] at he
    rw [cubeSize]
    exact he
  · intro h d A hA i j k l
    have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
    have he := h d hd A ((rowCondition A).mp hA) i j k l
    simp only [sameZ]
    rw [cubeSize] at he
    exact he

end Sub.S11081
