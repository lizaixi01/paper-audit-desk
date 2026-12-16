import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s11

def amalgamatedDuplicationIdeal (R : Type*) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p : R × R | ∃ r i : R, i ∈ I ∧ p = (r, r + i)}
  one_mem' := by
    refine ⟨1, 0, Ideal.zero_mem I, ?_⟩
    ext <;> simp
  mul_mem' := by
    intro p q hp hq
    rcases hp with ⟨r, i, hi, rfl⟩
    rcases hq with ⟨s, j, hj, rfl⟩
    refine ⟨r * s, r * j + s * i + i * j, ?_, ?_⟩
    · exact Ideal.add_mem I (Ideal.add_mem I (I.mul_mem_left r hj) (I.mul_mem_left s hi)) (I.mul_mem_right j hi)
    · ext <;> simp <;> ring
  add_mem' := by
    intro p q hp hq
    rcases hp with ⟨r, i, hi, rfl⟩
    rcases hq with ⟨s, j, hj, rfl⟩
    refine ⟨r + s, i + j, Ideal.add_mem I hi hj, ?_⟩
    ext <;> simp <;> ring
  zero_mem' := by
    refine ⟨0, 0, Ideal.zero_mem I, ?_⟩
    ext <;> simp
  neg_mem' := by
    intro p hp
    rcases hp with ⟨r, i, hi, rfl⟩
    refine ⟨-r, -i, neg_mem hi, ?_⟩
    ext <;> simp <;> ring

noncomputable def vPrimeMap (R : Type*) [CommRing R] (I : Ideal R) : ↥(amalgamatedDuplicationIdeal R I) →+* R :=
  (RingHom.fst R R).comp (Subring.subtype (amalgamatedDuplicationIdeal R I))

noncomputable def uPrimeMap (R : Type*) [CommRing R] (I : Ideal R) : ↥(amalgamatedDuplicationIdeal R I) →+* R × R :=
  Subring.subtype (amalgamatedDuplicationIdeal R I)

noncomputable def uMap (R : Type*) [CommRing R] (I : Ideal R) : R →+* R × (R ⧸ I) :=
  RingHom.prod (RingHom.id R) (Ideal.Quotient.mk I)

noncomputable def vMap (R : Type*) [CommRing R] (I : Ideal R) : R × R →+* R × (R ⧸ I) :=
  RingHom.prod (RingHom.fst R R) ((Ideal.Quotient.mk I).comp (RingHom.snd R R))

noncomputable def oOneIdeal (R : Type*) [CommRing R] (I : Ideal R) : Ideal ↥(amalgamatedDuplicationIdeal R I) :=
  RingHom.ker (vPrimeMap R I)

noncomputable def oTwoIdeal (R : Type*) [CommRing R] (I : Ideal R) : Ideal ↥(amalgamatedDuplicationIdeal R I) :=
  RingHom.ker ((RingHom.snd R R).comp (uPrimeMap R I))

noncomputable def oOneProdIdeal (R : Type*) [CommRing R] (I : Ideal R) : Ideal (R × R) :=
  RingHom.ker (vMap R I)

noncomputable def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (I : Ideal R), I ≠ ⊥ → I < ⊤ →
    (uMap R I).comp (vPrimeMap R I) = (vMap R I).comp (uPrimeMap R I) ∧
    (∀ {S : Type*} [CommRing S] (a : S →+* R) (b : S →+* R × R),
      (uMap R I).comp a = (vMap R I).comp b →
        ∃! c : S →+* ↥(amalgamatedDuplicationIdeal R I),
          (vPrimeMap R I).comp c = a ∧ (uPrimeMap R I).comp c = b) ∧
    oOneIdeal R I = RingHom.ker (vPrimeMap R I) ∧
    oOneProdIdeal R I = RingHom.ker (vMap R I) ∧
    (∀ p : R × R, p ∈ oOneProdIdeal R I ↔ p.1 = 0 ∧ p.2 ∈ I) ∧
    (∀ x : ↥(amalgamatedDuplicationIdeal R I), x ∈ oOneIdeal R I ↔ ∃ i : R, i ∈ I ∧ (x : R × R) = (0, i)) ∧
    (∀ x : ↥(amalgamatedDuplicationIdeal R I), x ∈ oOneIdeal R I ↔ (x : R × R) ∈ oOneProdIdeal R I) ∧
    oTwoIdeal R I = RingHom.ker ((RingHom.snd R R).comp (uPrimeMap R I)) ∧
    (∀ x : ↥(amalgamatedDuplicationIdeal R I), x ∈ oTwoIdeal R I ↔ (x : R × R).1 ∈ I ∧ (x : R × R).2 = 0) ∧
    Nonempty (↥(amalgamatedDuplicationIdeal R I) ⧸ oOneIdeal R I ≃+* R) ∧
    Nonempty (↥(amalgamatedDuplicationIdeal R I) ⧸ oTwoIdeal R I ≃+* R) ∧
    (IsDomain R →
      IsReduced ↥(amalgamatedDuplicationIdeal R I) ∧
      (oOneIdeal R I).IsPrime ∧
      (∀ P : Ideal ↥(amalgamatedDuplicationIdeal R I), P.IsPrime → P ≤ oOneIdeal R I → P = oOneIdeal R I) ∧
      (oTwoIdeal R I).IsPrime ∧
      (∀ P : Ideal ↥(amalgamatedDuplicationIdeal R I), P.IsPrime → P ≤ oTwoIdeal R I → P = oTwoIdeal R I) ∧
      (∀ Q : Ideal ↥(amalgamatedDuplicationIdeal R I), Q.IsPrime →
        (∀ P : Ideal ↥(amalgamatedDuplicationIdeal R I), P.IsPrime → P ≤ Q → P = Q) →
        Q = oOneIdeal R I ∨ Q = oTwoIdeal R I))

end Audit.A3549s11
