import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s11

def uHom (R : Type) [CommRing R] (I : Ideal R) : R →+* R × (R ⧸ I) :=
  RingHom.prod (RingHom.id R) (Ideal.Quotient.mk I)

def vHom (R : Type) [CommRing R] (I : Ideal R) : R × R →+* R × (R ⧸ I) :=
  RingHom.prod (RingHom.fst R R) ((Ideal.Quotient.mk I).comp (RingHom.snd R R))

def RJoinI (R : Type) [CommRing R] (I : Ideal R) : Subring (R × R) :=
  Subring.comap (vHom R I) (RingHom.range (uHom R I))

def vPrime (R : Type) [CommRing R] (I : Ideal R) : ↥(RJoinI R I) →+* R :=
  (RingHom.fst R R).comp (Subring.subtype (RJoinI R I))

def uPrime (R : Type) [CommRing R] (I : Ideal R) : ↥(RJoinI R I) →+* R × R :=
  Subring.subtype (RJoinI R I)

def O1Prod (R : Type) [CommRing R] (I : Ideal R) : Ideal (R × R) :=
  Ideal.prod ⊥ I

def O2Prod (R : Type) [CommRing R] (I : Ideal R) : Ideal (R × R) :=
  Ideal.prod I ⊥

def O1RI (R : Type) [CommRing R] (I : Ideal R) : Ideal ↥(RJoinI R I) :=
  Ideal.comap (uPrime R I) (O1Prod R I)

def O2RI (R : Type) [CommRing R] (I : Ideal R) : Ideal ↥(RJoinI R I) :=
  Ideal.comap (uPrime R I) (O2Prod R I)

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    (vHom R I).comp (uPrime R I) = (uHom R I).comp (vPrime R I) ∧
    (∀ (C : Type) [CommRing C] (f : C →+* R) (g : C →+* R × R),
      (uHom R I).comp f = (vHom R I).comp g →
      ∃! h : C →+* ↥(RJoinI R I), (vPrime R I).comp h = f ∧ (uPrime R I).comp h = g) ∧
    O1RI R I = RingHom.ker (vPrime R I) ∧
    O1Prod R I = RingHom.ker (vHom R I) ∧
    Ideal.map (uPrime R I) (O1RI R I) = O1Prod R I ∧
    O1RI R I = Ideal.comap (uPrime R I) (O1Prod R I) ∧
    O2RI R I = RingHom.ker ((RingHom.snd R R).comp (uPrime R I)) ∧
    O2RI R I = Ideal.comap (uPrime R I) (O2Prod R I) ∧
    Ideal.map (uPrime R I) (O2RI R I) = O2Prod R I ∧
    (∃ e : (↥(RJoinI R I) ⧸ O1RI R I) ≃+* R, True) ∧
    (∃ e : (↥(RJoinI R I) ⧸ O2RI R I) ≃+* R, True) ∧
    (IsDomain R →
      (∀ x : ↥(RJoinI R I), IsNilpotent x → x = 0) ∧
      O1RI R I ∈ Ideal.minimalPrimes (⊥ : Ideal ↥(RJoinI R I)) ∧
      O2RI R I ∈ Ideal.minimalPrimes (⊥ : Ideal ↥(RJoinI R I)) ∧
      ∀ P : Ideal ↥(RJoinI R I), P ∈ Ideal.minimalPrimes (⊥ : Ideal ↥(RJoinI R I)) →
        P = O1RI R I ∨ P = O2RI R I)

end Audit.A3549s11
