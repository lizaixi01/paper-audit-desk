import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s1

abbrev TQ (R : Type) [CommRing R] : Type := Localization (nonZeroDivisors R)

def EEclosed {R : Type} [CommRing R] (E : Submodule R (TQ R)) : Prop :=
  ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E

def REset {R : Type} [CommRing R] (E : Submodule R (TQ R)) : Set (TQ R) :=
  {z | ∃ r : R, ∃ e : TQ R, e ∈ E ∧ z = algebraMap R (TQ R) r + e}

def JEset {R : Type} [CommRing R] (E : Submodule R (TQ R)) (J : Ideal R) : Set (TQ R) :=
  {z | ∃ j : R, ∃ e : TQ R, e ∈ E ∧ j ∈ J ∧ z = algebraMap R (TQ R) j + e}

def ColonSet {R : Type} [CommRing R] (E : Submodule R (TQ R)) : Set (TQ R) :=
  {z | ∀ e ∈ E, z * e ∈ E}

def interER {R : Type} [CommRing R] (E : Submodule R (TQ R)) : Ideal R :=
  E.comap (Algebra.linearMap R (TQ R))

def RESub {R : Type} [CommRing R] (E : Submodule R (TQ R)) (h : EEclosed E) : Subring (TQ R) where
  carrier := REset E
  one_mem' := by
    refine ⟨1, 0, zero_mem E, ?_⟩
    simp
  mul_mem' := by
    intro a b ha hb
    obtain ⟨r, e, he, rfl⟩ := ha
    obtain ⟨s, f, hf, rfl⟩ := hb
    refine ⟨r * s, r • f + s • e + e * f, ?_, ?_⟩
    · exact add_mem (add_mem (E.smul_mem r hf) (E.smul_mem s he)) (h e he f hf)
    · simp [Algebra.smul_def]
      ring
  add_mem' := by
    intro a b ha hb
    obtain ⟨r, e, he, rfl⟩ := ha
    obtain ⟨s, f, hf, rfl⟩ := hb
    refine ⟨r + s, e + f, add_mem he hf, ?_⟩
    simp [map_add]
    ring
  zero_mem' := by
    refine ⟨0, 0, zero_mem E, ?_⟩
    simp
  neg_mem' := by
    intro a ha
    obtain ⟨r, e, he, rfl⟩ := ha
    refine ⟨-r, -e, neg_mem he, ?_⟩
    simp [map_neg]
    ring

def ColonSub {R : Type} [CommRing R] (E : Submodule R (TQ R)) : Subring (TQ R) where
  carrier := ColonSet E
  mul_mem' := by
    intro a b ha hb e he
    have hbe : b * e ∈ E := hb e he
    have habe : a * (b * e) ∈ E := ha (b * e) hbe
    rwa [mul_assoc]
  one_mem' := by
    intro e he
    simpa using he
  add_mem' := by
    intro a b ha hb e he
    rw [add_mul]
    exact add_mem (ha e he) (hb e he)
  zero_mem' := by
    intro e he
    simpa using zero_mem E
  neg_mem' := by
    intro a ha e he
    rw [neg_mul]
    exact neg_mem (ha e he)

def EIdeal {R : Type} [CommRing R] (E : Submodule R (TQ R)) (h : EEclosed E) : Ideal (RESub E h) where
  carrier := {x | (x : TQ R) ∈ E}
  add_mem' := by
    intro a b ha hb
    exact add_mem ha hb
  zero_mem' := zero_mem E
  smul_mem' := by
    intro s x hx
    obtain ⟨r, e, he, hs⟩ := s.2
    show (s.1 * x.1) ∈ E
    rw [hs]
    have h1 : algebraMap R (TQ R) r * x.1 ∈ E := by
      have hx2 := E.smul_mem r hx
      simpa [Algebra.smul_def] using hx2
    have h2 : e * x.1 ∈ E := h e he x.1 hx
    simpa [add_mul] using add_mem h1 h2

def JplusIdeal {R : Type} [CommRing R] (E : Submodule R (TQ R)) (J : Ideal R) (h : EEclosed E) : Ideal (RESub E h) where
  carrier := {x | (x : TQ R) ∈ JEset E J}
  add_mem' := by
    intro a b ha hb
    obtain ⟨j₁, e₁, he₁, hj₁, h₁⟩ := ha
    obtain ⟨j₂, e₂, he₂, hj₂, h₂⟩ := hb
    refine ⟨j₁ + j₂, e₁ + e₂, add_mem he₁ he₂, add_mem hj₁ hj₂, ?_⟩
    show a.1 + b.1 = algebraMap R (TQ R) (j₁ + j₂) + (e₁ + e₂)
    rw [h₁, h₂, map_add]
    ring
  zero_mem' := by
    refine ⟨0, 0, zero_mem E, zero_mem J, ?_⟩
    simp
  smul_mem' := by
    intro s x hx
    obtain ⟨r, e, he, hs⟩ := s.2
    obtain ⟨j, f, hf, hj, hxval⟩ := hx
    show s.1 * x.1 ∈ JEset E J
    rw [hs, hxval]
    refine ⟨r * j, r • f + j • e + e * f, ?_, ?_, ?_⟩
    · exact add_mem (add_mem (E.smul_mem r hf) (E.smul_mem j he)) (h e he f hf)
    · exact J.smul_mem r hj
    · simp [Algebra.smul_def, map_mul]
      ring

def mapRS {R : Type} [CommRing R] (E : Submodule R (TQ R)) (h : EEclosed E) : R →+* RESub E h where
  toFun r := ⟨algebraMap R (TQ R) r, ⟨r, 0, zero_mem E, by simp⟩⟩
  map_one' := by
    ext
    simp
  map_mul' := by
    intro a b
    ext
    simp [map_mul]
  map_zero' := by
    ext
    simp
  map_add' := by
    intro a b
    ext
    simp [map_add]

def phiC {R : Type} [CommRing R] (E : Submodule R (TQ R)) (h : EEclosed E) : R →+* ((RESub E h) ⧸ (EIdeal E h)) :=
  (Ideal.Quotient.mk (EIdeal E h)).comp (mapRS E h)

def phiD {R : Type} [CommRing R] (E : Submodule R (TQ R)) (J : Ideal R) (h : EEclosed E) : R →+* ((RESub E h) ⧸ (JplusIdeal E J h)) :=
  (Ideal.Quotient.mk (JplusIdeal E J h)).comp (mapRS E h)

def interJE {R : Type} [CommRing R] (E : Submodule R (TQ R)) (J : Ideal R) (h : EEclosed E) : Ideal R :=
  Ideal.comap (mapRS E h) (JplusIdeal E J h)

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (TQ R)) (J : Ideal R),
    ((EEclosed E ↔ ∃ S : Subring (TQ R), (∀ r : R, algebraMap R (TQ R) r ∈ S) ∧ (∀ e : TQ R, e ∈ E → e ∈ S) ∧ (∀ s : TQ R, s ∈ S → ∀ e : TQ R, e ∈ E → s * e ∈ E) ∧ (∀ s : TQ R, s ∈ S → ∀ e : TQ R, e ∈ E → e * s ∈ E))
    ∧ (∀ h : EEclosed E, RESub E h ≤ ColonSub E ∧ (∀ r : R, algebraMap R (TQ R) r ∈ RESub E h) ∧ (∀ e : TQ R, e ∈ E → e ∈ RESub E h) ∧ (∀ s : TQ R, s ∈ RESub E h → ∀ e : TQ R, e ∈ E → s * e ∈ E) ∧ (∀ s : TQ R, s ∈ RESub E h → ∀ e : TQ R, e ∈ E → e * s ∈ E))
    ∧ (∀ h : EEclosed E, Function.Surjective (phiC E h) ∧ RingHom.ker (phiC E h) = interER E)
    ∧ (∀ h : EEclosed E, EIdeal E h ≤ JplusIdeal E J h ∧ interJE E J h = RingHom.ker (phiD E J h) ∧ RingHom.ker (phiD E J h) = J ⊔ interER E))

end Audit.A3549s1
