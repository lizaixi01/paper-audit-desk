import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2192s1

def k2AdjMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = j then 0 else 1

def k2DegMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun _ => 1

def k2AlphaMatrix (alpha : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  alpha • k2DegMatrix + (1 - alpha) • k2AdjMatrix

def isRealEigenvalue {V : Type} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (lam : ℝ) : Prop :=
  ∃ x : V → ℝ, x ≠ 0 ∧ Matrix.mulVec M x = lam • x

def claim_1 : Prop :=
  ∀ lam : ℝ, isRealEigenvalue (k2AlphaMatrix 1) lam →
    |lam| < (1 : ℝ) * ((1 : ℕ) : ℝ) + 2 * (1 - (1 : ℝ)) * Real.sqrt (((1 : ℕ) : ℝ) - 1)

end Audit.A2192s1
