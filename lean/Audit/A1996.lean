import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1996

def degreeTwoVertex : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i=j then 1 else 0
def adjacencyTwoVertex : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i=j then 0 else 1

noncomputable def weighted (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => a*degreeTwoVertex i j+(1-a)*adjacencyTwoVertex i j

def eigenvalue (M : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ) : Prop :=
  ∃ w : Fin 2 → ℝ, w ≠ 0 ∧ M.mulVec w = fun i => x*w i

def claim_1 : Prop :=
  ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ x : ℝ, eigenvalue (weighted a) x →
    |x| < a*1+2*(1-a)*Real.sqrt (1-1)

def claim_2 : Prop := eigenvalue (weighted 1) 1

end Audit.A1996
