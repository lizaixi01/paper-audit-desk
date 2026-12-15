import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s13

def dupSubring (R : Type) [CommRing R] (I : Ideal R) : Subring (R × R) where
  carrier := {p | ∃ r i, i ∈ I ∧ p = (r, r + i)}
  mul_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r * s, r * f + s * e + e * f, ?_, ?_⟩
    · exact I.add_mem (I.add_mem (I.mul_mem_left r hf) (I.mul_mem_left s he)) (I.mul_mem_right f he)
    · ext <;> simp <;> ring
  one_mem' := by
    refine ⟨1, 0, I.zero_mem, ?_⟩
    ext <;> simp
  add_mem' := by
    rintro _ _ ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r + s, e + f, I.add_mem he hf, ?_⟩
    ext <;> simp <;> ring
  zero_mem' := by
    refine ⟨0, 0, I.zero_mem, ?_⟩
    ext <;> simp
  neg_mem' := by
    rintro _ ⟨r, e, he, rfl⟩
    refine ⟨-r, -e, I.neg_mem he, ?_⟩
    ext <;> simp <;> ring

def diagHom (R : Type) [CommRing R] (I : Ideal R) : R →+* dupSubring R I where
  toFun r := ⟨(r, r), ⟨r, 0, I.zero_mem, by simp⟩⟩
  map_one' := by ext <;> simp
  map_mul' := by intro x y; ext <;> simp
  map_zero' := by ext <;> simp
  map_add' := by intro x y; ext <;> simp

def projOneHom (R : Type) [CommRing R] (I : Ideal R) : dupSubring R I →+* R :=
  (RingHom.fst R R).comp (dupSubring R I).subtype

def jOne (R : Type) [CommRing R] (I J : Ideal R) : Ideal (dupSubring R I) :=
  Ideal.comap (projOneHom R I) J

def jTwo (R : Type) [CommRing R] (I J : Ideal R) : Ideal (dupSubring R I) :=
  Ideal.comap (dupSubring R I).subtype (Ideal.prod ⊤ J)

def jInter (R : Type) [CommRing R] (I J : Ideal R) : Ideal (dupSubring R I) :=
  jOne R I J ⊓ jTwo R I J

def jZero (R : Type) [CommRing R] (I J : Ideal R) : Ideal (dupSubring R I) :=
  Ideal.map (diagHom R I) J

def jOneSet (R : Type) [CommRing R] (I J : Ideal R) : Set (dupSubring R I) :=
  {x | ∃ j ∈ J, ∃ i ∈ I, x.1 = (j, j + i)}

def jTwoSet (R : Type) [CommRing R] (I J : Ideal R) : Set (dupSubring R I) :=
  {x | ∃ j ∈ J, ∃ i ∈ I, x.1 = (j + i, j)}

def jInterSetA (R : Type) [CommRing R] (I J : Ideal R) : Set (dupSubring R I) :=
  {x | ∃ j ∈ J, ∃ i ∈ I ⊓ J, x.1 = (j, j + i)}

def jInterSetB (R : Type) [CommRing R] (I J : Ideal R) : Set (dupSubring R I) :=
  {x | ∃ j₁ ∈ J, ∃ j₂ ∈ J, x.1 = (j₁, j₂) ∧ j₁ - j₂ ∈ I}

def jZeroSet (R : Type) [CommRing R] (I J : Ideal R) : Set (dupSubring R I) :=
  {x | ∃ j ∈ J, ∃ i ∈ J * I, x.1 = (j, j + i)}

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (I J : Ideal R), I ≠ ⊤ → I ≠ ⊥ →
    (jOne R I J = Ideal.comap (dupSubring R I).subtype (Ideal.prod J ⊤) ∧
      jOne R I J = Ideal.comap (dupSubring R I).subtype (Ideal.prod J (J ⊔ I)) ∧
      (jOne R I J : Set (dupSubring R I)) = jOneSet R I J ∧
      (J = I →
        Subtype.val '' (jOne R I J : Set (dupSubring R I)) =
          ((Ideal.prod J J : Ideal (R × R)) : Set (R × R)))) ∧
    (jTwo R I J = Ideal.comap (dupSubring R I).subtype (Ideal.prod ⊤ J) ∧
      (jTwo R I J : Set (dupSubring R I)) = jTwoSet R I J) ∧
    ((jInter R I J = Ideal.comap (dupSubring R I).subtype (Ideal.prod J J)) ∧
      (jInter R I J : Set (dupSubring R I)) = jInterSetA R I J ∧
      (jInter R I J : Set (dupSubring R I)) = jInterSetB R I J) ∧
    ((jZero R I J : Set (dupSubring R I)) = jZeroSet R I J) ∧
    (jZero R I J ≤ jOne R I J ⊓ jTwo R I J) ∧
    ((jOne R I J = jTwo R I J) ↔ I ≤ J) ∧
    ((I ⊔ J = ⊤) → jZero R I J = jOne R I J ⊓ jTwo R I J) ∧
    (Ideal.comap (diagHom R I) (jOne R I J) = J ∧
      Ideal.comap (diagHom R I) (jTwo R I J) = J ∧
      Ideal.comap (diagHom R I) (jZero R I J) = J ∧
      Ideal.comap (diagHom R I) (jInter R I J) = J)

end Audit.A3549s13
