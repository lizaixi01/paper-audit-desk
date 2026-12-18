import Audit.A3008
import Audit.A3008s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3008s2

open Finset

theorem zero_trig (n : ℕ) (a : ℕ → ℝ) :
    Audit.A3008.trigPoly n a 0 = ∑ k ∈ range (n + 1), a k := by
  unfold Audit.A3008.trigPoly
  apply sum_congr rfl
  intro k hk
  rw [mul_zero, Real.cos_zero, mul_one]

theorem inf_readback (n : ℕ) :
    Audit.A3008.Vn Audit.A3008.inPprinted n = Audit.A3008s2.printedInf n := by
  unfold Audit.A3008.Vn Audit.A3008.ratioSet Audit.A3008s2.printedInf
  congr 1
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    refine ⟨a,ha,?_⟩
    unfold Audit.A3008.landauRatio
    rw [zero_trig]
  · rintro ⟨a,ha,rfl⟩
    refine ⟨a,ha,?_⟩
    unfold Audit.A3008.landauRatio
    rw [zero_trig]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3008.claim_2 ↔ Audit.A3008s2.claim_1 := by
  unfold Audit.A3008.claim_2 Audit.A3008s2.claim_1
  have he : (fun k : ℕ => Audit.A3008.Vn Audit.A3008.inPprinted (k+1)) =
      (fun k : ℕ => Audit.A3008s2.printedInf (k+1)) := funext (fun k => inf_readback (k+1))
  rw [he]

end Sub.S3008s2
