import Mathlib
import Audit.A3551
import Audit.A3551s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s12

open Audit.A3551 Audit.A3551s12

private theorem generic {p q r : ℕ} [Fact p.Prime] (M : Matrix (Fin q) (Fin r) (ZMod p)) :
    Audit.A3551.IsGenericMatrix M ↔ Audit.A3551s12.IsGenericMatrix M := by
  constructor
  · exact fun h k I J => (h k I J).ne_zero
  · exact fun h k I J => isUnit_iff_ne_zero.mpr (h k I J)

private theorem kernels {p q r : ℕ} (M : Matrix (Fin q) (Fin r) (ZMod p)) :
    leftKernel M = leftKer M := by
  have e : Matrix.mulVecLin M.transpose = Matrix.vecMulLinear M := by
    apply LinearMap.ext
    intro x
    exact Matrix.mulVec_transpose M x
  unfold leftKernel leftKer
  rw [e]

theorem solution : Audit.A3551.claim_12 ↔ Audit.A3551s12.claim_1 := by
  constructor
  · intro h q r p hr hq hp lo hi M hm
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI := Fintype.ofFinite (leftKer M)
    have he := h q r p hr hq hp lo hi M ((generic M).mpr hm)
    rw [kernels, Nat.card_eq_fintype_card]
    exact he
  · intro h q r p hr hq hp lo hi M hm
    letI : Fact p.Prime := ⟨hp⟩
    letI : NeZero p := ⟨hp.ne_zero⟩
    letI := Fintype.ofFinite (leftKer M)
    have he := h q r p hr hq hp lo hi M ((generic M).mp hm)
    rw [kernels, Nat.card_eq_fintype_card] at he
    exact he

end Sub.S3551s12
