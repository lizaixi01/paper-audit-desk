import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s2

universe u v

class ESqSub (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) : Prop where
  mul_closed : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E

def rPlusESet (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) : Set T :=
  {z | ∃ r : R, ∃ e ∈ E, z = algebraMap R T r + e}

theorem rPlusE_zero (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) : (0 : T) ∈ rPlusESet R T E :=
  ⟨0, 0, E.zero_mem, by simp⟩

theorem rPlusE_one (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) : (1 : T) ∈ rPlusESet R T E :=
  ⟨1, 0, E.zero_mem, by simp⟩

theorem rPlusE_add (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) {x y : T} (hx : x ∈ rPlusESet R T E) (hy : y ∈ rPlusESet R T E) :
    x + y ∈ rPlusESet R T E := by
  obtain ⟨r, e, he, rfl⟩ := hx
  obtain ⟨s, f, hf, rfl⟩ := hy
  refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
  simp only [map_add]
  abel

theorem rPlusE_neg (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) {x : T} (hx : x ∈ rPlusESet R T E) : -x ∈ rPlusESet R T E := by
  obtain ⟨r, e, he, rfl⟩ := hx
  refine ⟨-r, -e, E.neg_mem he, ?_⟩
  simp only [map_neg]
  abel

theorem rPlusE_mul (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) [ESqSub R T E] {x y : T}
    (hx : x ∈ rPlusESet R T E) (hy : y ∈ rPlusESet R T E) :
    x * y ∈ rPlusESet R T E := by
  obtain ⟨r, e, he, rfl⟩ := hx
  obtain ⟨s, f, hf, rfl⟩ := hy
  have hrf : algebraMap R T r * f ∈ E := by
    rw [← Algebra.smul_def]
    exact E.smul_mem r hf
  have hse : algebraMap R T s * e ∈ E := by
    rw [← Algebra.smul_def]
    exact E.smul_mem s he
  have hef : e * f ∈ E := ESqSub.mul_closed e he f hf
  refine ⟨r * s, algebraMap R T r * f + algebraMap R T s * e + e * f,
    E.add_mem (E.add_mem hrf hse) hef, ?_⟩
  simp only [map_mul]
  ring

def rPlusE (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) [ESqSub R T E] : Subring T :=
  { carrier := rPlusESet R T E
    zero_mem' := rPlusE_zero R T E
    one_mem' := rPlusE_one R T E
    add_mem' := fun hx hy => rPlusE_add R T E hx hy
    neg_mem' := fun hx => rPlusE_neg R T E hx
    mul_mem' := fun hx hy => rPlusE_mul R T E hx hy }

def dotMul (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) [ESqSub R T E] (p q : R × E) : R × E :=
  (p.1 * q.1,
    ⟨p.1 • (q.2 : T) + q.1 • (p.2 : T) + (p.2 : T) * (q.2 : T),
      E.add_mem (E.add_mem (E.smul_mem _ q.2.prop) (E.smul_mem _ p.2.prop))
        (ESqSub.mul_closed _ p.2.prop _ q.2.prop)⟩)

def jFun (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) [ESqSub R T E] (p : R × E) : R × (rPlusE R T E) :=
  (p.1, ⟨algebraMap R T p.1 + (p.2 : T), ⟨p.1, (p.2 : T), p.2.prop, rfl⟩⟩)

def iFun (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (r : R) : R × E := (r, 0)

def claim_1 : Prop :=
  ∀ (R : Type u) (T : Type v) [CommRing R] [CommRing T] [Algebra R T] [IsFractionRing R T]
    (E : Submodule R T) [ESqSub R T E],
    ∃ (instMul : Mul (R × E)) (instAdd : Add (R × E)) (instOne : One (R × E))
      (instZero : Zero (R × E)) (instNeg : Neg (R × E)),
      letI := instMul
      letI := instAdd
      letI := instOne
      letI := instZero
      letI := instNeg
      ∃ (instRing : Ring (R × E)),
        letI := instRing
        (∀ p q : R × E, p * q = dotMul R T E p q)
        ∧ (∀ p q : R × E, p + q = (p.1 + q.1, ⟨(p.2 : T) + (q.2 : T), E.add_mem p.2.prop q.2.prop⟩))
        ∧ ((1 : R × E) = (1, 0))
        ∧ ((0 : R × E) = (0, 0))
        ∧ (∀ p : R × E, -p = (-p.1, ⟨-(p.2 : T), E.neg_mem p.2.prop⟩))
        ∧ (∀ p q : R × E, jFun R T E (p * q) = jFun R T E p * jFun R T E q)
        ∧ (∀ p q : R × E, jFun R T E (p + q) = jFun R T E p + jFun R T E q)
        ∧ (jFun R T E 0 = 0)
        ∧ (jFun R T E 1 = 1)
        ∧ Function.Injective (jFun R T E)
        ∧ (∀ a b : R, iFun R T E (a * b) = iFun R T E a * iFun R T E b)
        ∧ (∀ a b : R, iFun R T E (a + b) = iFun R T E a + iFun R T E b)
        ∧ (iFun R T E 0 = 0)
        ∧ (iFun R T E 1 = 1)
        ∧ Function.Injective (iFun R T E)

end Audit.A3549s2
