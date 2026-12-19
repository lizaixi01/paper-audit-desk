import Mathlib
import Audit.A1869

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7694

open Audit.A1869

theorem prove_claim_1 : Audit.A1869.claim_1 := by
  intro m n R _ A W U V hA hW
  rw [Matrix.det_add_mul (U * W) V.transpose hA, mul_assoc, mul_comm W.det,
    ← Matrix.det_mul, Matrix.add_mul, Matrix.nonsing_inv_mul W hW, Matrix.mul_assoc _ U W]

theorem prove_claim_2 : Audit.A1869.claim_2 := by
  intro m n R _ A U V hA
  exact ⟨Matrix.det_add_mul U V.transpose hA, Matrix.det_one_add_mul_comm U V.transpose⟩

open MvPolynomial

theorem prove_claim_3 : Audit.A1869.claim_3 := by
  intro s hs
  obtain _ | _ | n := s
  · omega
  · norm_num [cayleyOperator, determinantTwo, pderiv_mul, pderiv_X]
  · simp only [cayleyOperator, pderiv_pow, Nat.add_sub_cancel, pderiv_mul, Derivation.map_natCast,
      determinantTwo, map_sub, pderiv_X]
    norm_num
    ring

end Sub.S7694
