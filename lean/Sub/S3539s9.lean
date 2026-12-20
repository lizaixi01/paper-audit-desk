import Mathlib
import Audit.A3539
import Audit.A3539s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s9

universe u v
open Polynomial

set_option maxHeartbeats 100000 in
private theorem transport3539 {K : Type u} {L : Type v} [Field K] [Field L]
    (e : K ≃+* L) (m n : ℕ) (a : Kˣ)
    (h : (X ^ m - C ((Units.map e.toMonoidHom a : Lˣ) : L) ∣
      (X ^ n - 1 : Polynomial L)) ↔ m * orderOf (Units.map e.toMonoidHom a) ∣ n) :
    (X ^ m - C (a : K) ∣ (X ^ n - 1 : Polynomial K)) ↔ m * orderOf a ∣ n := by
  have hd := Polynomial.map_dvd_map' e.toRingHom
    (x := X ^ m - C (a : K)) (y := (X ^ n - 1 : Polynomial K))
  simp only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,Polynomial.map_one] at hd
  change (X ^ m - C ((Units.map e.toMonoidHom a : Lˣ) : L) ∣ (X ^ n - 1 : Polynomial L)) ↔
    (X ^ m - C (a : K) ∣ (X ^ n - 1 : Polynomial K)) at hd
  have ho := orderOf_injective (Units.map e.toMonoidHom) (Units.map_injective e.injective) a
  rw [← hd,← ho]
  exact h

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3539.claim_9.{u} ↔ Audit.A3539s9.claim_1.{v} := by
  unfold Audit.A3539.claim_9 Audit.A3539s9.claim_1
  constructor
  · intro h K _ _ m n hm hn a
    let e : K ≃+* Shrink.{u} K := (Shrink.ringEquiv.{u,v} K).symm
    exact transport3539.{v,u} e m n a (h (Shrink.{u} K) m n (Units.map e.toMonoidHom a) hm hn)
  · intro h K _ _ m n a hm hn
    let e : K ≃+* Shrink.{v} K := (Shrink.ringEquiv.{v,u} K).symm
    exact transport3539.{u,v} e m n a (h (Shrink.{v} K) m n hm hn (Units.map e.toMonoidHom a))

end Sub.S3539s9
