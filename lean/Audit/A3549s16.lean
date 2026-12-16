import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s16

def rJoinI (R : Type) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p | ∃ r i, i ∈ I ∧ p = (r, r + i)}
  mul_mem' := by
    rintro p q ⟨r, i, hi, rfl⟩ ⟨s, j, hj, rfl⟩
    refine ⟨r * s, r * j + s * i + i * j, ?_, ?_⟩
    · exact add_mem (add_mem (I.mul_mem_left r hj) (I.mul_mem_left s hi)) (I.mul_mem_left i hj)
    · ext <;> simp <;> ring
  one_mem' := by
    refine ⟨1, 0, Ideal.zero_mem I, ?_⟩
    ext <;> simp
  add_mem' := by
    rintro p q ⟨r, i, hi, rfl⟩ ⟨s, j, hj, rfl⟩
    refine ⟨r + s, i + j, add_mem hi hj, ?_⟩
    ext <;> simp <;> ring
  zero_mem' := by
    refine ⟨0, 0, Ideal.zero_mem I, ?_⟩
    ext <;> simp
  neg_mem' := by
    rintro p ⟨r, i, hi, rfl⟩
    refine ⟨-r, -i, neg_mem hi, ?_⟩
    ext <;> simp <;> ring

def tildeU (R : Type) [CommRing R] (I : Ideal R) : (R ⧸ I) →+* (R ⧸ I) × (R ⧸ I) :=
  RingHom.prod (RingHom.id (R ⧸ I)) (RingHom.id (R ⧸ I))

def tildeV (R : Type) [CommRing R] (I : Ideal R) : (R × R) →+* (R ⧸ I) × (R ⧸ I) :=
  RingHom.prod ((Ideal.Quotient.mk I).comp (RingHom.fst R R)) ((Ideal.Quotient.mk I).comp (RingHom.snd R R))

def tildeUPrime (R : Type) [CommRing R] (I : Ideal R) : ↥(rJoinI R I) →+* (R × R) :=
  Subring.subtype (rJoinI R I)

def tildeVPrime (R : Type) [CommRing R] (I : Ideal R) : ↥(rJoinI R I) →+* (R ⧸ I) :=
  (Ideal.Quotient.mk I).comp ((RingHom.fst R R).comp (Subring.subtype (rJoinI R I)))

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R),
    I ≠ ⊤ → I ≠ ⊥ →
    (tildeV R I).comp (tildeUPrime R I) = (tildeU R I).comp (tildeVPrime R I) ∧
    ∀ (S : Type) [CommRing S] (a : S →+* (R × R)) (b : S →+* (R ⧸ I)),
      (tildeV R I).comp a = (tildeU R I).comp b →
      ∃! φ : S →+* ↥(rJoinI R I),
        (tildeUPrime R I).comp φ = a ∧ (tildeVPrime R I).comp φ = b

end Audit.A3549s16
