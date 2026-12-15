import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s8

def rPlusE (R : Type*) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subalgebra R (FractionRing R) where
  carrier := {z | ∃ r : R, ∃ e ∈ E, z = algebraMap R (FractionRing R) r + e}
  add_mem' := by
    rintro z w ⟨r, e, he, hz⟩ ⟨s, f, hf, hw⟩
    refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
    rw [hz, hw, map_add]
    ring
  mul_mem' := by
    rintro z w ⟨r, e, he, hz⟩ ⟨s, f, hf, hw⟩
    have hrf : algebraMap R (FractionRing R) r * f ∈ E := by
      have h := E.smul_mem r hf
      rwa [Algebra.smul_def] at h
    have hse : algebraMap R (FractionRing R) s * e ∈ E := by
      have h := E.smul_mem s he
      rwa [Algebra.smul_def] at h
    refine ⟨r * s, algebraMap R (FractionRing R) r * f + algebraMap R (FractionRing R) s * e + e * f,
      E.add_mem (E.add_mem hrf hse) (hE e he f hf), ?_⟩
    rw [hz, hw, map_mul]
    ring
  zero_mem' := ⟨0, 0, E.zero_mem, by simp⟩
  one_mem' := ⟨1, 0, E.zero_mem, by simp⟩
  algebraMap_mem' := fun r => ⟨r, 0, E.zero_mem, by simp⟩

def amalgamatedDuplication (R : Type*) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (R × FractionRing R) where
  carrier := {p | ∃ r : R, ∃ e ∈ E, p = (r, algebraMap R (FractionRing R) r + e)}
  add_mem' := by
    rintro p q ⟨r, e, he, hp⟩ ⟨s, f, hf, hq⟩
    refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
    rw [hp, hq]
    apply Prod.ext
    · rfl
    · show algebraMap R (FractionRing R) r + e + (algebraMap R (FractionRing R) s + f)
        = algebraMap R (FractionRing R) (r + s) + (e + f)
      rw [map_add]
      ring
  mul_mem' := by
    rintro p q ⟨r, e, he, hp⟩ ⟨s, f, hf, hq⟩
    have hrf : algebraMap R (FractionRing R) r * f ∈ E := by
      have h := E.smul_mem r hf
      rwa [Algebra.smul_def] at h
    have hse : algebraMap R (FractionRing R) s * e ∈ E := by
      have h := E.smul_mem s he
      rwa [Algebra.smul_def] at h
    refine ⟨r * s, algebraMap R (FractionRing R) r * f + algebraMap R (FractionRing R) s * e + e * f,
      E.add_mem (E.add_mem hrf hse) (hE e he f hf), ?_⟩
    rw [hp, hq]
    apply Prod.ext
    · rfl
    · show (algebraMap R (FractionRing R) r + e) * (algebraMap R (FractionRing R) s + f)
        = algebraMap R (FractionRing R) (r * s)
          + (algebraMap R (FractionRing R) r * f + algebraMap R (FractionRing R) s * e + e * f)
      rw [map_mul]
      ring
  zero_mem' := ⟨0, 0, E.zero_mem, Prod.ext rfl (by simp)⟩
  one_mem' := ⟨1, 0, E.zero_mem, Prod.ext rfl (by simp)⟩
  neg_mem' := by
    rintro p ⟨r, e, he, hp⟩
    refine ⟨-r, -e, E.neg_mem he, ?_⟩
    rw [hp]
    apply Prod.ext
    · rfl
    · show -(algebraMap R (FractionRing R) r + e)
        = algebraMap R (FractionRing R) (-r) + -e
      rw [map_neg]
      ring

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (E : Submodule R (FractionRing R))
    (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E),
    (∃ d ∈ nonZeroDivisors R, ∀ e ∈ E, ∃ r : R,
      algebraMap R (FractionRing R) r = algebraMap R (FractionRing R) d * e) →
    List.TFAE [IsNoetherianRing R,
      IsNoetherian R (rPlusE R E hE),
      IsNoetherianRing (R × rPlusE R E hE),
      IsNoetherianRing (amalgamatedDuplication R E hE)]

end Audit.A3549s8
