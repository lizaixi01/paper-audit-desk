import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s15

def RIsub (R : Type) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {x | ∃ r : R, ∃ i ∈ I, x = (r, r + i)}
  mul_mem' := by
    rintro x y ⟨r, i, hi, rfl⟩ ⟨s, j, hj, rfl⟩
    refine ⟨r * s, r * j + s * i + i * j, ?_, ?_⟩
    · have h1 : r * j ∈ I := by
        simpa [smul_eq_mul] using I.smul_mem r hj
      have h2 : s * i ∈ I := by
        simpa [smul_eq_mul] using I.smul_mem s hi
      have h3 : i * j ∈ I := by
        rw [mul_comm i j]
        simpa [smul_eq_mul] using I.smul_mem j hi
      exact add_mem (add_mem h1 h2) h3
    · ext <;> simp <;> ring
  one_mem' := ⟨1, 0, zero_mem I, by ext <;> simp⟩
  add_mem' := by
    rintro x y ⟨r, i, hi, rfl⟩ ⟨s, j, hj, rfl⟩
    refine ⟨r + s, i + j, add_mem hi hj, ?_⟩
    ext <;> simp <;> ring
  zero_mem' := ⟨0, 0, zero_mem I, by ext <;> simp⟩
  neg_mem' := by
    rintro x ⟨r, i, hi, rfl⟩
    refine ⟨-r, -i, neg_mem hi, ?_⟩
    ext <;> simp <;> ring

def O1RI (R : Type) [CommRing R] (I : Ideal R) : Ideal (RIsub R I) :=
  Ideal.comap (RIsub R I).subtype (Ideal.prod ⊥ I)

def O2RI (R : Type) [CommRing R] (I : Ideal R) : Ideal (RIsub R I) :=
  Ideal.comap (RIsub R I).subtype (Ideal.prod I ⊥)

def P1RI (R : Type) [CommRing R] (I P : Ideal R) : Ideal (RIsub R I) :=
  Ideal.comap (RIsub R I).subtype (Ideal.prod P ⊤)

def P2RI (R : Type) [CommRing R] (I P : Ideal R) : Ideal (RIsub R I) :=
  Ideal.comap (RIsub R I).subtype (Ideal.prod ⊤ P)

def PcalRI (R : Type) [CommRing R] (I P : Ideal R) : Ideal (RIsub R I) :=
  P1RI R I P ⊓ P2RI R I P

def Vset {A : Type} [CommRing A] (J : Ideal A) : Set (PrimeSpectrum A) :=
  {p | J ≤ p.asIdeal}

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    (Nonempty (↥((Vset (Ideal.prod ⊥ I : Ideal (R × R)))ᶜ) ≃ₜ ↥((Vset (O1RI R I))ᶜ)) ∧
    Nonempty (↥((Vset (Ideal.prod I ⊥ : Ideal (R × R)))ᶜ) ≃ₜ ↥((Vset (O2RI R I))ᶜ)) ∧
    Nonempty (↥((Vset (Ideal.prod ⊥ I : Ideal (R × R)))ᶜ) ≃ₜ ↥((Vset I)ᶜ)) ∧
    Nonempty (↥((Vset (Ideal.prod I ⊥ : Ideal (R × R)))ᶜ) ≃ₜ ↥((Vset I)ᶜ)) ∧
    (∀ (P : Ideal R) [P.IsPrime], ¬ I ≤ P →
      ∀ [hP1 : (P1RI R I P).IsPrime] [hP2 : (P2RI R I P).IsPrime]
        [hb1 : (Ideal.prod P ⊤ : Ideal (R × R)).IsPrime]
        [hb2 : (Ideal.prod ⊤ P : Ideal (R × R)).IsPrime],
        Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime (P1RI R I P)) ∧
        Nonempty (Localization.AtPrime (P1RI R I P) ≃+* Localization.AtPrime (Ideal.prod P ⊤ : Ideal (R × R))) ∧
        Nonempty (Localization.AtPrime P ≃+* Localization.AtPrime (P2RI R I P)) ∧
        Nonempty (Localization.AtPrime (P2RI R I P) ≃+* Localization.AtPrime (Ideal.prod ⊤ P : Ideal (R × R)))) ∧
    Nonempty (↥(Vset (O1RI R I) ∩ Vset (O2RI R I)) ≃ₜ ↥(Vset I)) ∧
    (∀ (P : Ideal R) [P.IsPrime], I ≤ P →
      ∀ [hPc : (PcalRI R I P).IsPrime],
        Nonempty (Localization.AtPrime (PcalRI R I P) ≃+*
          ↥(RIsub (Localization.AtPrime P) (Ideal.map (algebraMap R (Localization.AtPrime P)) I)))))

end Audit.A3549s15
