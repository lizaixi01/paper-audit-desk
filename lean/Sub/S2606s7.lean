import Mathlib
import Audit.A2606
import Audit.A2606s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2606s7

open scoped BigOperators

theorem solution : Audit.A2606.claim_7 ↔ Audit.A2606s7.claim_1 := by
  unfold Audit.A2606.claim_7 Audit.A2606s7.claim_1
  have eq {n : ℕ} (W : Matrix (Fin n) (Fin n) ℤ) (L : Fin n → Fin n → Fin n) :
      Audit.A2606.blockMat W L = Audit.A2606s7.fromLatin W L := by
    ext i j
    simp only [Audit.A2606.blockMat, Audit.A2606.colBlock, Audit.A2606.colVec, Matrix.of_apply, dif_pos (L i.1 j.1).isLt, Audit.A2606s7.fromLatin]
  simp only [Audit.A2606.weighIs, Audit.A2606.isLatin, Audit.A2606.weighUnb, Audit.A2606.primeMat, Audit.A2606s7.weighing, Audit.A2606s7.signed, Audit.A2606s7.latin, Audit.A2606s7.extra, eq]
  rfl

end Sub.S2606s7
