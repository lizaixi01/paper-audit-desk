import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s26

noncomputable def example63Count (r h : ℕ) : ℕ :=
  Fintype.card {M : Matrix (Fin 3) (Fin 4) (ZMod 4) //
    M.rank = r ∧ ∑ i : Fin 3,
      (if i.val < h then M i (⟨i.val, by omega⟩ : Fin 4) else 0) = 0}

def claim_1 : Prop :=
  (example63Count 0 1 = 1 ∧ example63Count 1 1 = 2283 ∧
   example63Count 2 1 = 381780 ∧ example63Count 3 1 = 3810240) ∧
  (example63Count 0 2 = 1 ∧ example63Count 1 2 = 1515 ∧
   example63Count 2 2 = 336468 ∧ example63Count 3 2 = 3856320) ∧
  (example63Count 0 3 = 1 ∧ example63Count 1 3 = 132 ∧
   example63Count 2 3 = 337428 ∧ example63Count 3 3 = 3855552)

end Audit.A2823s26
