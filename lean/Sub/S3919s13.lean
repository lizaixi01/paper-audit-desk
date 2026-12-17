import Mathlib
import Audit.A3919
import Audit.A3919s13

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3919s13

open Set Filter
open scoped BigOperators

private theorem entropy_product {m n : ℕ} (L : Fin m → Fin n → ℝ) :
    Audit.A3919.entropyR L 2 =
      Real.log (((∏ i, Real.rpow (Audit.A3919.rowMass L i) (Audit.A3919.rowMass L i)) *
        (∏ j, Real.rpow (Audit.A3919.colMass L j) (Audit.A3919.colMass L j))) /
        (∏ i, ∏ j, Real.rpow (L i j) (L i j)) ^ 2) := by
  unfold Audit.A3919.entropyR Audit.A3919.productR
  rw [Real.rpow_two]
  rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3919.claim_13 ↔ Audit.A3919s13.claim_1 := by
  unfold Audit.A3919.claim_13 Audit.A3919s13.claim_1
  constructor
  · intro first m n hm hn L h
    letI : NeZero m := ⟨hm.ne'⟩
    letI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨he,⟨hp,hc⟩,hr⟩ := first m n L h
    rw [entropy_product] at hr
    exact ⟨he,fun t ht => (hp t ht).1,fun t ht => (hp t ht).2,
      ⟨fun k t ht => (hc k t ht).1, fun k t ht => (hc k t ht).2⟩,hr⟩
  · intro second m n _ _ L h
    obtain ⟨he,hp,hd,⟨hc,hs⟩,hr⟩ := second m n (Nat.pos_of_ne_zero (NeZero.ne m))
      (Nat.pos_of_ne_zero (NeZero.ne n)) L h
    refine ⟨he,⟨fun t ht => ⟨hp t ht,hd t ht⟩,fun k t ht => ⟨hc k t ht,hs k t ht⟩⟩,?_⟩
    rw [entropy_product]
    exact hr

end Sub.S3919s13
