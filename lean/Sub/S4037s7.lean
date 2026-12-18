import Audit.A4037
import Audit.A4037s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4037s7

open Finset

theorem rotationBridge {n : ℕ} (w : Audit.A4037s7.Word n) :
    Audit.A4037.gcRot w = Audit.A4037s7.timesOmega w := by
  funext i
  unfold Audit.A4037.gcRot Audit.A4037.gcMul Audit.A4037.gcOmega Audit.A4037s7.timesOmega
  apply Prod.ext
  · change 0*(w i).1 + 1*(w i).2 = (w i).2
    rw [zero_mul,one_mul,zero_add]
  · change 0*(w i).2 + 1*(w i).1 + 1*(w i).2 = (w i).1+(w i).2
    rw [zero_mul,one_mul,zero_add,one_mul]

theorem linearBridge {n : ℕ} (C : Finset (Audit.A4037s7.Word n)) :
    Audit.A4037.gcLinear (Audit.A4037.gcAsSet C) ↔ Audit.A4037s7.linear C := by
  unfold Audit.A4037.gcLinear Audit.A4037.gcAdditive Audit.A4037s7.linear
  constructor
  · rintro ⟨hadd,hrot⟩
    refine ⟨hadd,fun u hu => ?_⟩
    rw [← rotationBridge]
    exact hrot u hu
  · rintro ⟨hadd,hrot⟩
    refine ⟨hadd,fun u hu => ?_⟩
    rw [rotationBridge]
    exact hrot u hu

theorem minimumBridge {n : ℕ} (C : Finset (Audit.A4037s7.Word n)) (d : ℕ) :
    Audit.A4037.gcMinOf (Audit.A4037.gcAsSet C) d ↔ Audit.A4037s7.minimumNonzero (C : Set (Audit.A4037s7.Word n)) d := by
  unfold Audit.A4037.gcMinOf Audit.A4037s7.minimumNonzero
  exact and_comm

theorem codeBridge {n : ℕ} (k d : ℕ) (C : Finset (Audit.A4037s7.Word n)) :
    (Audit.A4037.gcCodeOn k d C ∧ Audit.A4037.gcLinear (Audit.A4037.gcAsSet C)) ↔
    Audit.A4037s7.quantumLinear k d C := by
  unfold Audit.A4037.gcCodeOn Audit.A4037s7.quantumLinear
  rw [Fintype.card_fin]
  constructor
  · rintro ⟨⟨hk,hadd,hself,hcard,hd,hzero⟩,hlin⟩
    refine ⟨hk,hcard,(linearBridge C).mp hlin,hself,hd,?_⟩
    intro he
    obtain ⟨heq,hmin⟩ := hzero he
    exact ⟨heq,(minimumBridge C d).mp hmin⟩
  · rintro ⟨hk,hcard,hlin,hself,hd,hzero⟩
    have hl := (linearBridge C).mpr hlin
    refine ⟨⟨hk,hl.1,hself,hcard,hd,?_⟩,hl⟩
    intro he
    obtain ⟨heq,hmin⟩ := hzero he
    exact ⟨heq,(minimumBridge C d).mpr hmin⟩

theorem existsBridge (n k d : ℕ) :
    Audit.A4037.gcLinearCode n k d ↔
      ∃ C : Finset (Audit.A4037s7.Word n), Audit.A4037s7.quantumLinear k d C := by
  unfold Audit.A4037.gcLinearCode
  exact exists_congr (codeBridge k d)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4037.claim_7 ↔ Audit.A4037s7.claim_1 := by
  unfold Audit.A4037.claim_7 Audit.A4037s7.claim_1
  constructor
  · intro h n k d C hC a m ha horth
    obtain ⟨hc,hl⟩ := (codeBridge k d C).mpr hC
    obtain ⟨k',d',hk,hd,hD⟩ := h n k d C hc hl m a ha horth
    exact ⟨k',d',hk,hd,(existsBridge (n-m) k' d').mp hD⟩
  · intro h n k d C hc hl m a ha horth
    obtain ⟨k',d',hk,hd,hD⟩ := h n k d C ((codeBridge k d C).mp ⟨hc,hl⟩) a m ha horth
    exact ⟨k',d',hk,hd,(existsBridge (n-m) k' d').mpr hD⟩

end Sub.S4037s7
