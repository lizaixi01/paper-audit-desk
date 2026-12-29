import Mathlib
import Audit.A3549
import Audit.A3549s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s1

open Audit.A3549 Audit.A3549s1

private theorem JE {R : Type} [CommRing R] (E : Submodule R (TQ R)) (J : Ideal R)
    (h : EEclosed E) : JplusIdeal E J h = JPlusE R E h J := by
  ext z
  constructor
  · rintro ⟨j,e,a,b,c⟩
    exact ⟨j,b,e,a,c⟩
  · rintro ⟨j,b,e,a,c⟩
    exact ⟨j,e,a,b,c⟩

private def statement {R : Type} [CommRing R] (E : Submodule R (TQ R)) (J : Ideal R)
    (h : EEclosed E) (K : Ideal (RESub E h)) : Prop :=
  EIdeal E h ≤ K ∧ Ideal.comap (mapRS E h) K = RingHom.ker ((Ideal.Quotient.mk K).comp (mapRS E h)) ∧
  RingHom.ker ((Ideal.Quotient.mk K).comp (mapRS E h)) = J ⊔ interER E

private theorem transfer {R : Type} [CommRing R] (E : Submodule R (TQ R)) (J : Ideal R)
    (h : EEclosed E) : statement E J h (JplusIdeal E J h) ↔ statement E J h (JPlusE R E h J) :=
  (congrArg (statement E J h) (JE E J h)).to_iff

theorem solution : Audit.A3549.claim_1 ↔ Audit.A3549s1.claim_1 := by
  constructor
  · intro h R _ E J
    obtain ⟨p,q⟩ := h R E J
    refine ⟨⟨?_,?_⟩,?_,fun t => (q t).2.1,?_⟩
    · intro t
      obtain ⟨S,a,b,c⟩ := p.mp t
      refine ⟨S,a,b,c,?_⟩
      intro s hs e he
      rw [mul_comm]
      exact c s hs e he
    · rintro ⟨S,a,b,c,_⟩
      exact p.mpr ⟨S,a,b,c⟩
    · intro t
      obtain ⟨a,b,c,d⟩ := (q t).1
      refine ⟨a,b,c,d,?_⟩
      intro s hs e he
      rw [mul_comm]
      exact d s hs e he
    · intro t
      exact (transfer E J t).mpr (q t).2.2
  · intro h R _ E J
    obtain ⟨p,q,u,v⟩ := h R E J
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro t
      obtain ⟨S,a,b,c,_⟩ := p.mp t
      exact ⟨S,a,b,c⟩
    · rintro ⟨S,a,b,c⟩
      apply p.mpr
      refine ⟨S,a,b,c,?_⟩
      intro s hs e he
      rw [mul_comm]
      exact c s hs e he
    · intro t
      obtain ⟨a,b,c,d,_⟩ := q t
      refine ⟨⟨a,b,c,d⟩,u t,?_⟩
      exact (transfer E J t).mp (v t)

end Sub.S3549s1
