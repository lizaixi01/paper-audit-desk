import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s9

abbrev Tot (R : Type) [CommRing R] := Localization (nonZeroDivisors R)

def RplusSub (R : Type) [CommRing R] (E : Submodule R (Tot R)) : Submodule R (Tot R) :=
  (Submodule.map (Algebra.linearMap R (Tot R)) ⊤) ⊔ E

def RplusRing (R : Type) [CommRing R] (E : Submodule R (Tot R))
    (hEE : ∀ e : Tot R, e ∈ E → ∀ f : Tot R, f ∈ E → e * f ∈ E) : Subring (Tot R) where
  carrier := {x | ∃ r : R, ∃ e : Tot R, e ∈ E ∧ x = algebraMap R (Tot R) r + e}
  mul_mem' := by
    rintro x y ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r * s, r • f + s • e + e * f, add_mem (add_mem (E.smul_mem r hf) (E.smul_mem s he)) (hEE e he f hf), ?_⟩
    rw [map_mul]
    simp only [Algebra.smul_def]
    ring
  one_mem' := ⟨1, 0, zero_mem E, by simp⟩
  add_mem' := by
    rintro x y ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r + s, e + f, add_mem he hf, ?_⟩
    rw [map_add]
    abel
  zero_mem' := ⟨0, 0, zero_mem E, by simp⟩
  neg_mem' := by
    rintro x ⟨r, e, he, rfl⟩
    refine ⟨-r, -e, neg_mem he, ?_⟩
    rw [map_neg]
    abel

def JoinRing (R : Type) [CommRing R] (E : Submodule R (Tot R))
    (hEE : ∀ e : Tot R, e ∈ E → ∀ f : Tot R, f ∈ E → e * f ∈ E) : Subring (Tot R × Tot R) where
  carrier := {x | ∃ r : R, ∃ e : Tot R, e ∈ E ∧ x = (algebraMap R (Tot R) r, algebraMap R (Tot R) r + e)}
  mul_mem' := by
    rintro x y ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r * s, r • f + s • e + e * f, add_mem (add_mem (E.smul_mem r hf) (E.smul_mem s he)) (hEE e he f hf), ?_⟩
    apply Prod.ext
    · show algebraMap R (Tot R) r * algebraMap R (Tot R) s = algebraMap R (Tot R) (r * s)
      rw [map_mul]
    · show (algebraMap R (Tot R) r + e) * (algebraMap R (Tot R) s + f) = algebraMap R (Tot R) (r * s) + (r • f + s • e + e * f)
      simp only [Algebra.smul_def, map_mul]
      ring
  one_mem' := by
    refine ⟨1, 0, zero_mem E, ?_⟩
    apply Prod.ext
    · simp
    · simp
  add_mem' := by
    rintro x y ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r + s, e + f, add_mem he hf, ?_⟩
    apply Prod.ext
    · show algebraMap R (Tot R) r + algebraMap R (Tot R) s = algebraMap R (Tot R) (r + s)
      rw [map_add]
    · show (algebraMap R (Tot R) r + e) + (algebraMap R (Tot R) s + f) = algebraMap R (Tot R) (r + s) + (e + f)
      rw [map_add]
      abel
  zero_mem' := by
    refine ⟨0, 0, zero_mem E, ?_⟩
    apply Prod.ext
    · simp
    · simp
  neg_mem' := by
    rintro x ⟨r, e, he, rfl⟩
    refine ⟨-r, -e, neg_mem he, ?_⟩
    apply Prod.ext
    · show -algebraMap R (Tot R) r = algebraMap R (Tot R) (-r)
      rw [map_neg]
    · show -(algebraMap R (Tot R) r + e) = algebraMap R (Tot R) (-r) + -e
      rw [map_neg]
      abel

def ProdRing (R : Type) [CommRing R] (E : Submodule R (Tot R))
    (hEE : ∀ e : Tot R, e ∈ E → ∀ f : Tot R, f ∈ E → e * f ∈ E) : Subring (Tot R × Tot R) where
  carrier := {x | ∃ r : R, ∃ s : R, ∃ e : Tot R, e ∈ E ∧ x = (algebraMap R (Tot R) r, algebraMap R (Tot R) s + e)}
  mul_mem' := by
    rintro x y ⟨r, s, e, he, rfl⟩ ⟨r', s', f, hf, rfl⟩
    refine ⟨r * r', s * s', s • f + s' • e + e * f, add_mem (add_mem (E.smul_mem s hf) (E.smul_mem s' he)) (hEE e he f hf), ?_⟩
    apply Prod.ext
    · show algebraMap R (Tot R) r * algebraMap R (Tot R) r' = algebraMap R (Tot R) (r * r')
      rw [map_mul]
    · show (algebraMap R (Tot R) s + e) * (algebraMap R (Tot R) s' + f) = algebraMap R (Tot R) (s * s') + (s • f + s' • e + e * f)
      simp only [Algebra.smul_def, map_mul]
      ring
  one_mem' := by
    refine ⟨1, 1, 0, zero_mem E, ?_⟩
    apply Prod.ext
    · simp
    · simp
  add_mem' := by
    rintro x y ⟨r, s, e, he, rfl⟩ ⟨r', s', f, hf, rfl⟩
    refine ⟨r + r', s + s', e + f, add_mem he hf, ?_⟩
    apply Prod.ext
    · show algebraMap R (Tot R) r + algebraMap R (Tot R) r' = algebraMap R (Tot R) (r + r')
      rw [map_add]
    · show (algebraMap R (Tot R) s + e) + (algebraMap R (Tot R) s' + f) = algebraMap R (Tot R) (s + s') + (e + f)
      rw [map_add]
      abel
  zero_mem' := by
    refine ⟨0, 0, 0, zero_mem E, ?_⟩
    apply Prod.ext
    · simp
    · simp
  neg_mem' := by
    rintro x ⟨r, s, e, he, rfl⟩
    refine ⟨-r, -s, -e, neg_mem he, ?_⟩
    apply Prod.ext
    · show -algebraMap R (Tot R) r = algebraMap R (Tot R) (-r)
      rw [map_neg]
    · show -(algebraMap R (Tot R) s + e) = algebraMap R (Tot R) (-s) + -e
      rw [map_neg]
      abel

def DiagRing (R : Type) [CommRing R] : Subring (Tot R × Tot R) :=
  (RingHom.prod (algebraMap R (Tot R)) (algebraMap R (Tot R))).range

def IntClosSet {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Set B :=
  letI : Algebra A B := f.toAlgebra
  {x | IsIntegral A x}

def CompleteIntClosSet {B : Type} [CommRing B] (A : Subring B) : Set B :=
  {x | ∃ d : B, d ∈ A ∧ d ∈ nonZeroDivisors B ∧ ∀ n : ℕ, d * x ^ n ∈ A}

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (Tot R))
    (hEE : ∀ e : Tot R, e ∈ E → ∀ f : Tot R, f ∈ E → e * f ∈ E),
    ((IntClosSet (Subring.subtype (JoinRing R E hEE)) =
        IntClosSet (algebraMap R (Tot R)) ×ˢ IntClosSet (Subring.subtype (RplusRing R E hEE))) ∧
     (IntClosSet (Subring.subtype (ProdRing R E hEE)) =
        IntClosSet (algebraMap R (Tot R)) ×ˢ IntClosSet (Subring.subtype (RplusRing R E hEE))) ∧
     (Module.Finite R (RplusSub R E) →
        IntClosSet (Subring.subtype (DiagRing R)) =
          IntClosSet (algebraMap R (Tot R)) ×ˢ IntClosSet (Subring.subtype (RplusRing R E hEE)))) ∧
    ((∃ r : R, r ∈ nonZeroDivisors R ∧ algebraMap R (Tot R) r ∈ E) →
     (Nonempty (Tot (JoinRing R E hEE) ≃+* (Tot R × Tot R)) ∧
      Nonempty (Tot (ProdRing R E hEE) ≃+* (Tot R × Tot R)) ∧
      CompleteIntClosSet (ProdRing R E hEE) = CompleteIntClosSet (JoinRing R E hEE)))

end Audit.A3549s9
