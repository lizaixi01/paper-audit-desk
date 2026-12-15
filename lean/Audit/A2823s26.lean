import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s26

instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

noncomputable abbrev F4 := GaloisField 2 2

noncomputable def hTrace (M : Matrix (Fin 3) (Fin 4) F4) (h : Nat) : F4 :=
  ∑ i : Fin 3, if i.val < h then M i (Fin.castSucc i) else 0

noncomputable def nCount (r h : Nat) : Nat :=
  Nat.card { M : Matrix (Fin 3) (Fin 4) F4 // Matrix.rank M = r ∧ hTrace M h = 0 }

def claim_1 : Prop :=
  nCount 0 1 = 1 ∧ nCount 1 1 = 2283 ∧ nCount 2 1 = 381780 ∧ nCount 3 1 = 3810240 ∧
  nCount 0 2 = 1 ∧ nCount 1 2 = 1515 ∧ nCount 2 2 = 336468 ∧ nCount 3 2 = 3856320 ∧
  nCount 0 3 = 1 ∧ nCount 1 3 = 132 ∧ nCount 2 3 = 337428 ∧ nCount 3 3 = 3855552

end Audit.A2823s26
