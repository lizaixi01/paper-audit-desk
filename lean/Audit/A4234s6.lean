import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4234s6

/-- First matrix in equation (1.2) of arXiv:math/0509024v4. -/
def knopX : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by decide⟩

/-- Second matrix in equation (1.2) of arXiv:math/0509024v4. -/
def knopY : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 1, 1], by decide⟩

/-- Section 1.2 equation (1.2) free generation example of arXiv:math/0509024v4:
The two matrices in (1.2) generate a free subgroup of SL_2(Z). -/
def claim_1 : Prop :=
  IsFreeGroup (Subgroup.closure ({knopX, knopY} : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))

end Audit.A4234s6
