import Mathlib
import Audit.A3308
import Audit.A3308s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3308s18

theorem solution : Audit.A3308.claim_18 ↔ Audit.A3308s18.claim_1 := by
  constructor
  · intro h m n hm hn lam hpos alp bet halp hbet
    haveI : NeZero m := ⟨by omega⟩
    haveI : NeZero n := ⟨by omega⟩
    have hres := h m n lam hpos
    simpa [Audit.A3308.productR, Audit.A3308.rowMass, Audit.A3308.colMass, ← halp, ← hbet] using hres
  · intro h m n _ _ L hpos
    have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    have hres := h m n hm hn L hpos
      (fun i => Finset.univ.sum (fun j => L i j))
      (fun j => Finset.univ.sum (fun i => L i j))
      (fun i => rfl) (fun j => rfl)
    simpa [Audit.A3308.productR, Audit.A3308.rowMass, Audit.A3308.colMass] using hres

end Sub.S3308s18
