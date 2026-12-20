import Mathlib
import Audit.A3539
import Audit.A3539s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3539s3

universe u v
open Polynomial

set_option maxHeartbeats 100000 in
private theorem mapCycl3539 {K : Type u} {L : Type v} [Field K] [Field L]
    (e : K →+* L) (r m n : ℕ)
    (h : cyclotomic (m*r^n) K = (cyclotomic (m*r) K).comp (X^(r^(n-1)))) :
    cyclotomic (m*r^n) L = (cyclotomic (m*r) L).comp (X^(r^(n-1))) := by
  have ht := congrArg (Polynomial.map e) h
  simpa only [map_cyclotomic,Polynomial.map_comp,Polynomial.map_pow,Polynomial.map_X] using ht

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3539.claim_3.{u} ↔ Audit.A3539s3.claim_1 := by
  unfold Audit.A3539.claim_3 Audit.A3539s3.claim_1
  constructor
  · intro h p e r m n _ he hr hm hn
    letI : Fintype (GaloisField p e) := Fintype.ofFinite _
    let f : Shrink.{u} (GaloisField p e) ≃+* GaloisField p e := Shrink.ringEquiv.{u,0} _
    exact mapCycl3539 f.toRingHom r m n (h (Shrink.{u} (GaloisField p e)) r m n hr hm hn)
  · intro h K _ _ r m n hr hm hn
    obtain ⟨p,hchar,e,hp,hcard⟩ := FiniteField.card' K
    letI : Fact p.Prime := ⟨hp⟩
    letI : Fintype (GaloisField p (e : ℕ)) := Fintype.ofFinite _
    have he : 0 < (e : ℕ) := e.prop
    have hcard' : Fintype.card (GaloisField p (e : ℕ)) = p^(e : ℕ) := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card p (e : ℕ) (Nat.ne_of_gt he)
    let f : GaloisField p (e : ℕ) ≃+* K := FiniteField.ringEquivOfCardEq (hcard'.trans hcard.symm)
    exact mapCycl3539 f.toRingHom r m n (h p e r m n he hr hm hn)

end Sub.S3539s3
