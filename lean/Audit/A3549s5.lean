import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s5

abbrev TotQuot (R : Type*) [CommRing R] : Type _ :=
  Localization (nonZeroDivisors R)

def RplusSubring (R : Type*) [CommRing R] (E : Submodule R (TotQuot R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (TotQuot R) where
  carrier := {z | ∃ r : R, ∃ e : TotQuot R, e ∈ E ∧ z = algebraMap R (TotQuot R) r + e}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨r, e, he, rfl⟩ := hx
    obtain ⟨s, f, hf, rfl⟩ := hy
    refine ⟨r * s, algebraMap R (TotQuot R) r * f + algebraMap R (TotQuot R) s * e + e * f, ?_, ?_⟩
    · apply E.add_mem
      · apply E.add_mem
        · rw [← Algebra.smul_def]
          exact E.smul_mem r hf
        · rw [← Algebra.smul_def]
          exact E.smul_mem s he
      · exact hEE e he f hf
    · rw [map_mul]
      ring
  one_mem' := by
    refine ⟨1, 0, E.zero_mem, ?_⟩
    simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨r, e, he, rfl⟩ := hx
    obtain ⟨s, f, hf, rfl⟩ := hy
    refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
    rw [map_add]
    abel
  zero_mem' := by
    refine ⟨0, 0, E.zero_mem, ?_⟩
    simp
  neg_mem' := by
    intro x hx
    obtain ⟨r, e, he, rfl⟩ := hx
    refine ⟨-r, -e, E.neg_mem he, ?_⟩
    rw [map_neg]
    abel

def EplusIdeal (R : Type*) [CommRing R] (E : Submodule R (TotQuot R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Ideal (RplusSubring R E hEE) where
  carrier := {y | (y : TotQuot R) ∈ E}
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_setOf_eq, Subring.coe_add]
    exact E.add_mem hx hy
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Subring.coe_zero]
    exact E.zero_mem
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_setOf_eq, smul_eq_mul, Subring.coe_mul] at hx ⊢
    obtain ⟨r, e, he, hc⟩ := c.2
    rw [hc]
    have h1 : algebraMap R (TotQuot R) r * x ∈ E := by
      rw [← Algebra.smul_def]
      exact E.smul_mem r hx
    have h2 : e * x ∈ E := hEE e he x hx
    have := E.add_mem h1 h2
    convert this using 1
    ring

def RJoinESubring (R : Type*) [CommRing R] (E : Submodule R (TotQuot R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (R × RplusSubring R E hEE) where
  carrier := {p | ∃ e : TotQuot R, e ∈ E ∧ (p.2 : TotQuot R) = algebraMap R (TotQuot R) p.1 + e}
  mul_mem' := by
    intro x y hx hy
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨f, hf, hye⟩ := hy
    refine ⟨algebraMap R (TotQuot R) x.1 * f + algebraMap R (TotQuot R) y.1 * e + e * f, ?_, ?_⟩
    · apply E.add_mem
      · apply E.add_mem
        · rw [← Algebra.smul_def]
          exact E.smul_mem x.1 hf
        · rw [← Algebra.smul_def]
          exact E.smul_mem y.1 he
      · exact hEE e he f hf
    · simp only [Prod.fst_mul, Prod.snd_mul, Subring.coe_mul, map_mul]
      rw [hxe, hye]
      ring
  one_mem' := by
    refine ⟨0, E.zero_mem, ?_⟩
    simp
  add_mem' := by
    intro x y hx hy
    obtain ⟨e, he, hxe⟩ := hx
    obtain ⟨f, hf, hye⟩ := hy
    refine ⟨e + f, E.add_mem he hf, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Subring.coe_add, map_add]
    rw [hxe, hye]
    abel
  zero_mem' := by
    refine ⟨0, E.zero_mem, ?_⟩
    simp
  neg_mem' := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := hx
    refine ⟨-e, E.neg_mem he, ?_⟩
    simp only [Prod.fst_neg, Prod.snd_neg, Subring.coe_neg, map_neg]
    rw [hxe]
    abel

def mapVFun (R : Type*) [CommRing R] (E : Submodule R (TotQuot R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    (R × RplusSubring R E hEE) →+* R × (RplusSubring R E hEE ⧸ EplusIdeal R E hEE) :=
  (RingHom.fst R (RplusSubring R E hEE)).prod
    ((Ideal.Quotient.mk (EplusIdeal R E hEE)).comp (RingHom.snd R (RplusSubring R E hEE)))

def mapUFun (R : Type*) [CommRing R] (E : Submodule R (TotQuot R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    R →+* R × (RplusSubring R E hEE ⧸ EplusIdeal R E hEE) :=
  (RingHom.id R).prod
    ((Ideal.Quotient.mk (EplusIdeal R E hEE)).comp
      ((algebraMap R (TotQuot R)).codRestrict (RplusSubring R E hEE) (by
        intro r
        exact ⟨r, 0, E.zero_mem, by simp⟩)))

def mapV'Fun (R : Type*) [CommRing R] (E : Submodule R (TotQuot R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    RJoinESubring R E hEE →+* R :=
  (RingHom.fst R (RplusSubring R E hEE)).comp (Subring.subtype (RJoinESubring R E hEE))

def mapU'Fun (R : Type*) [CommRing R] (E : Submodule R (TotQuot R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    RJoinESubring R E hEE →+* R × RplusSubring R E hEE :=
  Subring.subtype (RJoinESubring R E hEE)

def claim_1 : Prop :=
  ∀ (R : Type*) [CommRing R] (E : Submodule R (TotQuot R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E),
    Function.Surjective (mapVFun R E hEE) ∧
    Function.Injective (mapUFun R E hEE) ∧
    Function.Surjective (mapV'Fun R E hEE) ∧
    Function.Injective (mapU'Fun R E hEE) ∧
    (mapVFun R E hEE) ⁻¹' (Set.range (mapUFun R E hEE)) =
      (RJoinESubring R E hEE : Set (R × RplusSubring R E hEE)) ∧
    (mapVFun R E hEE).comp (mapU'Fun R E hEE) =
      (mapUFun R E hEE).comp (mapV'Fun R E hEE) ∧
    ∀ {Z : Type*} [CommRing Z] (f : Z →+* R) (g : Z →+* R × RplusSubring R E hEE),
      (mapUFun R E hEE).comp f = (mapVFun R E hEE).comp g →
      ∃! h : Z →+* RJoinESubring R E hEE,
        (mapV'Fun R E hEE).comp h = f ∧ (mapU'Fun R E hEE).comp h = g

end Audit.A3549s5
