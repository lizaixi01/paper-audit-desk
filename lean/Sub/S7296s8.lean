import Mathlib
import Audit.A7296
import Audit.A7296s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7296s8

open PowerSeries

set_option maxHeartbeats 100000 in
theorem third_bridge (n k : ℕ) (l : ℂ) (a b : ℝ) :
    Audit.A7296.smkY3 n k l a b = Audit.A7296s8.thirdNumber n k l a b := by
  unfold Audit.A7296.smkY3 Audit.A7296.smkExp Audit.A7296s8.thirdNumber
  simp only [mul_assoc]

set_option maxHeartbeats 100000 in
theorem central_bridge (n k : ℕ) :
    Audit.A7296.smkCent n k = Audit.A7296s8.centralNumber n k := by
  simp only [Audit.A7296.smkCent,Audit.A7296.smkExp,Audit.A7296s8.centralNumber,
    rescale_one,RingHom.id_apply,map_ofNat]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A7296.claim_8 ↔ Audit.A7296s8.claim_1 := by
  unfold Audit.A7296.claim_8 Audit.A7296s8.claim_1
  simp only [third_bridge,central_bridge]
  constructor
  · rintro ⟨he,ho⟩ n k
    exact ⟨he n k,ho n k⟩
  · intro h
    exact ⟨fun n k => (h n k).1,fun n k => (h n k).2⟩

end Sub.S7296s8
