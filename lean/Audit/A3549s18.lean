import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s18

open PrimeSpectrum

abbrev TR (R : Type) [CommRing R] : Type := Localization (nonZeroDivisors R)

def RplusSub (R : Type) [CommRing R] (E : Submodule R (TR R))
    (hEE : ∀ e : TR R, e ∈ E → ∀ f : TR R, f ∈ E → e * f ∈ E) :
    Subring (TR R) where
  carrier := {z | ∃ r : R, ∃ e : TR R, e ∈ E ∧ z = algebraMap R (TR R) r + e}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨r, e, he, haeq⟩ := ha
    obtain ⟨s, f, hf, hbeq⟩ := hb
    have h1 : algebraMap R (TR R) r * f ∈ E := by
      rw [← Algebra.smul_def]
      exact E.smul_mem r hf
    have h2 : algebraMap R (TR R) s * e ∈ E := by
      rw [← Algebra.smul_def]
      exact E.smul_mem s he
    have h3 : e * f ∈ E := hEE e he f hf
    refine ⟨r * s, algebraMap R (TR R) r * f + algebraMap R (TR R) s * e + e * f,
      E.add_mem (E.add_mem h1 h2) h3, ?_⟩
    rw [haeq, hbeq, map_mul]
    ring
  one_mem' := by
    refine ⟨1, 0, E.zero_mem, ?_⟩
    simp
  add_mem' := by
    intro a b ha hb
    obtain ⟨r, e, he, haeq⟩ := ha
    obtain ⟨s, f, hf, hbeq⟩ := hb
    refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
    rw [haeq, hbeq, map_add]
    ring
  zero_mem' := by
    refine ⟨0, 0, E.zero_mem, ?_⟩
    simp
  neg_mem' := by
    intro a ha
    obtain ⟨r, e, he, haeq⟩ := ha
    refine ⟨-r, -e, E.neg_mem he, ?_⟩
    rw [haeq, map_neg]
    ring

def RjoinSub (R : Type) [CommRing R] (E : Submodule R (TR R))
    (hEE : ∀ e : TR R, e ∈ E → ∀ f : TR R, f ∈ E → e * f ∈ E) :
    Subring (R × ↥(RplusSub R E hEE)) where
  carrier := {p | ∃ e : TR R, e ∈ E ∧ (p.2 : TR R) = algebraMap R (TR R) p.1 + e}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨e, he, haeq⟩ := ha
    obtain ⟨f, hf, hbeq⟩ := hb
    have h1 : algebraMap R (TR R) a.1 * f ∈ E := by
      rw [← Algebra.smul_def]
      exact E.smul_mem a.1 hf
    have h2 : algebraMap R (TR R) b.1 * e ∈ E := by
      rw [← Algebra.smul_def]
      exact E.smul_mem b.1 he
    have h3 : e * f ∈ E := hEE e he f hf
    refine ⟨algebraMap R (TR R) a.1 * f + algebraMap R (TR R) b.1 * e + e * f,
      E.add_mem (E.add_mem h1 h2) h3, ?_⟩
    simp only [Prod.fst_mul, Prod.snd_mul, Subring.coe_mul, map_mul]
    rw [haeq, hbeq]
    ring
  one_mem' := by
    refine ⟨0, E.zero_mem, ?_⟩
    simp
  add_mem' := by
    intro a b ha hb
    obtain ⟨e, he, haeq⟩ := ha
    obtain ⟨f, hf, hbeq⟩ := hb
    refine ⟨e + f, E.add_mem he hf, ?_⟩
    simp only [Prod.fst_add, Prod.snd_add, Subring.coe_add, map_add]
    rw [haeq, hbeq]
    ring
  zero_mem' := by
    refine ⟨0, E.zero_mem, ?_⟩
    simp
  neg_mem' := by
    intro a ha
    obtain ⟨e, he, haeq⟩ := ha
    refine ⟨-e, E.neg_mem he, ?_⟩
    simp only [Prod.fst_neg, Prod.snd_neg, Subring.coe_neg, map_neg]
    rw [haeq]
    ring

def EidealRplus (R : Type) [CommRing R] (E : Submodule R (TR R))
    (hEE : ∀ e : TR R, e ∈ E → ∀ f : TR R, f ∈ E → e * f ∈ E) :
    Ideal ↥(RplusSub R E hEE) where
  carrier := {x | (x : TR R) ∈ E}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Subring.coe_add] at ha hb ⊢
    exact E.add_mem ha hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq, Subring.coe_zero]
    exact E.zero_mem
  smul_mem' := by
    intro a x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    obtain ⟨r, e0, he0, haeq⟩ := a.2
    have h1 : algebraMap R (TR R) r * (x : TR R) ∈ E := by
      rw [← Algebra.smul_def]
      exact E.smul_mem r hx
    have h2 : e0 * (x : TR R) ∈ E := hEE e0 he0 (x : TR R) hx
    have h := E.add_mem h1 h2
    have hcoe : ((a • x : ↥(RplusSub R E hEE)) : TR R) =
        (algebraMap R (TR R) r + e0) * (x : TR R) := by
      simp only [smul_eq_mul, Subring.coe_mul]
      rw [haeq]
    rw [hcoe]
    have heq : (algebraMap R (TR R) r + e0) * (x : TR R) =
        algebraMap R (TR R) r * (x : TR R) + e0 * (x : TR R) := by ring
    rw [heq]
    exact h

def vPrime (R : Type) [CommRing R] (E : Submodule R (TR R))
    (hEE : ∀ e : TR R, e ∈ E → ∀ f : TR R, f ∈ E → e * f ∈ E) :
    ↥(RjoinSub R E hEE) →+* R :=
  (RingHom.fst R ↥(RplusSub R E hEE)).comp (RjoinSub R E hEE).subtype

def uPrime (R : Type) [CommRing R] (E : Submodule R (TR R))
    (hEE : ∀ e : TR R, e ∈ E → ∀ f : TR R, f ∈ E → e * f ∈ E) :
    ↥(RjoinSub R E hEE) →+* R × ↥(RplusSub R E hEE) :=
  (RjoinSub R E hEE).subtype

def O1join (R : Type) [CommRing R] (E : Submodule R (TR R))
    (hEE : ∀ e : TR R, e ∈ E → ∀ f : TR R, f ∈ E → e * f ∈ E) :
    Ideal ↥(RjoinSub R E hEE) :=
  Ideal.comap (vPrime R E hEE) ⊥

def O1prod (R : Type) [CommRing R] (E : Submodule R (TR R))
    (hEE : ∀ e : TR R, e ∈ E → ∀ f : TR R, f ∈ E → e * f ∈ E) :
    Ideal (R × ↥(RplusSub R E hEE)) :=
  Ideal.prod ⊥ (EidealRplus R E hEE)

def claim_1 : Prop :=
  ∀ (R : Type) [CommRing R] (E : Submodule R (TR R))
    (hEE : ∀ e : TR R, e ∈ E → ∀ f : TR R, f ∈ E → e * f ∈ E),
    Function.Surjective (PrimeSpectrum.comap (uPrime R E hEE)) ∧
    (∃ homeo :
        {z : PrimeSpectrum (R × ↥(RplusSub R E hEE)) //
          z ∉ PrimeSpectrum.zeroLocus (O1prod R E hEE)} ≃ₜ
        {y : PrimeSpectrum ↥(RjoinSub R E hEE) //
          y ∉ PrimeSpectrum.zeroLocus (O1join R E hEE)},
      ∀ z, (homeo z).1 = PrimeSpectrum.comap (uPrime R E hEE) z.1) ∧
    (∀ (Q : PrimeSpectrum (R × ↥(RplusSub R E hEE))),
      Q ∉ PrimeSpectrum.zeroLocus (O1prod R E hEE) →
      ∃ iso :
          Localization.AtPrime (PrimeSpectrum.comap (uPrime R E hEE) Q).asIdeal ≃+*
          Localization.AtPrime Q.asIdeal,
        ∀ a : ↥(RjoinSub R E hEE),
          iso (algebraMap ↥(RjoinSub R E hEE)
              (Localization.AtPrime (PrimeSpectrum.comap (uPrime R E hEE) Q).asIdeal) a) =
            algebraMap (R × ↥(RplusSub R E hEE))
              (Localization.AtPrime Q.asIdeal)
              (uPrime R E hEE a)) ∧
    (∃ homeo : PrimeSpectrum R ≃ₜ
        {y : PrimeSpectrum ↥(RjoinSub R E hEE) //
          y ∈ PrimeSpectrum.zeroLocus (O1join R E hEE)},
      ∀ x, (homeo x).1 = PrimeSpectrum.comap (vPrime R E hEE) x) ∧
    (∀ (Qq : PrimeSpectrum ↥(RjoinSub R E hEE)),
      Qq ∈ PrimeSpectrum.zeroLocus (O1join R E hEE) →
      ∃ iso : (↥(RjoinSub R E hEE) ⧸ Qq.asIdeal) ≃+*
          (R ⧸ Ideal.map (vPrime R E hEE) Qq.asIdeal),
        ∀ a : ↥(RjoinSub R E hEE),
          iso (Ideal.Quotient.mk Qq.asIdeal a) =
            Ideal.Quotient.mk (Ideal.map (vPrime R E hEE) Qq.asIdeal)
              (vPrime R E hEE a))

end Audit.A3549s18
