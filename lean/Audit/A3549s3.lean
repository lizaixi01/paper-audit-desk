import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s3

abbrev TotRing.{u} (R : Type u) [CommRing R] : Type u := Localization (nonZeroDivisors R)

def DottedSum.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R)) : Type u := R × E

def jMap.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R)) : DottedSum R E → R × TotRing R :=
  fun p => (p.1, algebraMap R (TotRing R) p.1 + (p.2 : TotRing R))

def diagMap.{u} (R : Type u) [CommRing R] : R →+* R × TotRing R :=
  RingHom.prod (RingHom.id R) (algebraMap R (TotRing R))

def RTriangle.{u} (R : Type u) [CommRing R] : Subring (R × TotRing R) :=
  RingHom.range (diagMap R)

def RplusE.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (TotRing R) where
  carrier := {z | ∃ r : R, ∃ e : TotRing R, e ∈ E ∧ z = algebraMap R (TotRing R) r + e}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨r, e, he, rfl⟩ := ha
    obtain ⟨s, f, hf, rfl⟩ := hb
    refine ⟨r * s, algebraMap R (TotRing R) r * f + algebraMap R (TotRing R) s * e + e * f, ?_, ?_⟩
    · apply E.add_mem
      · apply E.add_mem
        · have h1 : algebraMap R (TotRing R) r * f = r • f := by rw [Algebra.smul_def]
          rw [h1]
          exact E.smul_mem r hf
        · have h2 : algebraMap R (TotRing R) s * e = s • e := by rw [Algebra.smul_def]
          rw [h2]
          exact E.smul_mem s he
      · exact hEE e he f hf
    · push_cast
      ring
  one_mem' := by
    refine ⟨1, 0, E.zero_mem, ?_⟩
    simp
  add_mem' := by
    intro a b ha hb
    obtain ⟨r, e, he, rfl⟩ := ha
    obtain ⟨s, f, hf, rfl⟩ := hb
    refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
    push_cast
    ring
  zero_mem' := by
    refine ⟨0, 0, E.zero_mem, ?_⟩
    simp
  neg_mem' := by
    intro a ha
    obtain ⟨r, e, he, rfl⟩ := ha
    refine ⟨-r, -e, E.neg_mem he, ?_⟩
    push_cast
    ring

def RJoinE.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (R × TotRing R) where
  carrier := {x | ∃ r : R, ∃ e : TotRing R, e ∈ E ∧ x = (r, algebraMap R (TotRing R) r + e)}
  mul_mem' := by
    intro a b ha hb
    obtain ⟨r, e, he, rfl⟩ := ha
    obtain ⟨s, f, hf, rfl⟩ := hb
    refine ⟨r * s, algebraMap R (TotRing R) r * f + algebraMap R (TotRing R) s * e + e * f, ?_, ?_⟩
    · apply E.add_mem
      · apply E.add_mem
        · have h1 : algebraMap R (TotRing R) r * f = r • f := by rw [Algebra.smul_def]
          rw [h1]
          exact E.smul_mem r hf
        · have h2 : algebraMap R (TotRing R) s * e = s • e := by rw [Algebra.smul_def]
          rw [h2]
          exact E.smul_mem s he
      · exact hEE e he f hf
    · ext <;> simp <;> push_cast <;> ring
  one_mem' := by
    refine ⟨1, 0, E.zero_mem, ?_⟩
    ext <;> simp
  add_mem' := by
    intro a b ha hb
    obtain ⟨r, e, he, rfl⟩ := ha
    obtain ⟨s, f, hf, rfl⟩ := hb
    refine ⟨r + s, e + f, E.add_mem he hf, ?_⟩
    ext <;> simp <;> push_cast <;> ring
  zero_mem' := by
    refine ⟨0, 0, E.zero_mem, ?_⟩
    ext <;> simp
  neg_mem' := by
    intro a ha
    obtain ⟨r, e, he, rfl⟩ := ha
    refine ⟨-r, -e, E.neg_mem he, ?_⟩
    ext <;> simp <;> push_cast <;> ring

def projOne.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : (RJoinE R E hEE) →+* R :=
  (RingHom.fst R (TotRing R)).comp (Subring.subtype (RJoinE R E hEE))

def projTwoAux.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : (RJoinE R E hEE) →+* TotRing R :=
  (RingHom.snd R (TotRing R)).comp (Subring.subtype (RJoinE R E hEE))

def projTwo.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : (RJoinE R E hEE) →+* (RplusE R E hEE) :=
  RingHom.codRestrict (projTwoAux R E hEE) (RplusE R E hEE) (by
    intro x
    obtain ⟨r, e, he, hx⟩ := x.2
    have h2 : x.val.2 = algebraMap R (TotRing R) r + e := by rw [hx]
    show (projTwoAux R E hEE) x ∈ RplusE R E hEE
    rw [show (projTwoAux R E hEE) x = x.val.2 from rfl, h2]
    exact ⟨r, e, he, rfl⟩)

def idealOOne.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Ideal (RJoinE R E hEE) :=
  RingHom.ker (projOne R E hEE)

def idealOTwo.{u} (R : Type u) [CommRing R] (E : Submodule R (TotRing R))
    (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Ideal (RJoinE R E hEE) :=
  RingHom.ker (projTwo R E hEE)

def claim_1.{u} : Prop :=
  ∀ (R : Type u) [CommRing R] (E : Submodule R (TotRing R)),
    ∀ (hEE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E),
      (RingHom.range (diagMap R) = RTriangle R ∧
        Set.range (jMap R E) = (RJoinE R E hEE : Set (R × TotRing R)) ∧
        Nonempty (R ≃+* (RTriangle R)) ∧
        RTriangle R ≤ RJoinE R E hEE ∧
        RJoinE R E hEE ≤ ⊤) ∧
      (Nonempty ((RJoinE R E hEE) ⧸ (idealOOne R E hEE) ≃+* R) ∧
        Nonempty ((RJoinE R E hEE) ⧸ (idealOTwo R E hEE) ≃+* (RplusE R E hEE)) ∧
        (idealOOne R E hEE) ⊓ (idealOTwo R E hEE) = ⊥)

end Audit.A3549s3
