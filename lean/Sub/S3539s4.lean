import Mathlib
import Audit.A3539
import Audit.A3539s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s4

universe u v
open Polynomial

set_option maxHeartbeats 100000 in
private theorem mapProduct3539 {K : Type u} {L : Type v} [Field K] [Field L]
    (f : K →+* L) (n : ℕ)
    (h : (X^n-1 : Polynomial K) = ∏ d ∈ n.divisors, cyclotomic d K) :
    (X^n-1 : Polynomial L) = ∏ d ∈ n.divisors, cyclotomic d L := by
  simpa only [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_one,
    Polynomial.map_prod,map_cyclotomic] using congrArg (Polynomial.map f) h

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3539.claim_4.{u} ↔ Audit.A3539s4.claim_1 := by
  unfold Audit.A3539.claim_4 Audit.A3539s4.claim_1
  constructor
  · intro h q hq F _ _ hc n hn
    let f : Shrink.{u} F ≃+* F := Shrink.ringEquiv.{u,0} F
    exact mapProduct3539 f.toRingHom n (h (Shrink.{u} F) n hn)
  · intro h K _ _ n hn
    let f : Shrink.{0} K ≃+* K := Shrink.ringEquiv.{0,u} K
    obtain ⟨p,hchar,e,hp,hcard⟩ := FiniteField.card' (Shrink.{0} K)
    have ht := h (Fintype.card (Shrink.{0} K)) ⟨p,e,hp,e.prop,hcard.symm⟩ (Shrink.{0} K) rfl n hn
    exact mapProduct3539 f.toRingHom n ht

end Sub.S3539s4
