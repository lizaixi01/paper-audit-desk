import Mathlib
import Audit.A10905
import Audit.A10905s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11097

open Audit.A10905

theorem lfUnit {d : ℕ} (x : OptVec d) : ‖x‖ = 1 ↔ (∑ i, x i ^ 2) = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    nlinarith [norm_nonneg x]

theorem lfSlope {d : ℕ} (x : OptVec d) :
    ‖sphereSlope x‖ = Real.sqrt (∑ i, (4 * ((x i ^ 2 - ∑ j, x j ^ 4) * x i)) ^ 2) := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, sphereSlope, mul_assoc]

theorem solution : Audit.A10905.claim_11 ↔ Audit.A10905s11.claim_1 := by
  constructor
  · intro h d hd x hx eps q hg hs
    let y : OptVec d := WithLp.toLp 2 x
    obtain ⟨v,ht,hv,hf⟩ := h d hd y ((lfUnit y).mpr hx) (by rw [lfSlope]; exact hg) hs
    refine ⟨v.ofLp,?_,(lfUnit v).mp hv,hf⟩
    change ∑ i, v i * y i = 0
    simpa only [sphereTangent, mul_comm] using ht
  · intro h d hd x hx hg hs
    rw [lfSlope] at hg
    obtain ⟨v,ht,hv,hf⟩ := h d hd x.ofLp ((lfUnit x).mp hx) hg hs
    let w : OptVec d := WithLp.toLp 2 v
    refine ⟨w,?_,(lfUnit w).mpr hv,hf⟩
    simpa only [sphereTangent,w,PiLp.toLp_apply,mul_comm] using ht

end Sub.S11097
