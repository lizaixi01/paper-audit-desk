import Audit.A2678
import Audit.A2678s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2678s7

open Matrix
open scoped ComplexOrder

open scoped MatrixOrder in
theorem psd_factor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    A.PosSemidef ↔ ∃ C : Matrix (Fin n) (Fin n) ℂ, A = Cᴴ * C := by
  constructor
  · intro h
    obtain ⟨C,hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    exact ⟨C,hC⟩
  · rintro ⟨C,rfl⟩
    exact Matrix.posSemidef_conjTranspose_mul_self C

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2678.claim_7 ↔ Audit.A2678s7.claim_1 := by
  unfold Audit.A2678.claim_7 Audit.A2678s7.claim_1
  constructor
  · intro h n A B hA hB
    exact h n A B ((psd_factor A).mp hA) hB
  · intro h n A B hA hB
    exact h n A B ((psd_factor A).mpr hA) hB

end Sub.S2678s7
