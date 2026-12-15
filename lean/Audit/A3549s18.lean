import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3549s18

noncomputable def RpE (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring T where
  carrier := {z | ∃ r : R, ∃ e ∈ E, z = algebraMap R T r + e}
  zero_mem' := ⟨0, 0, E.zero_mem, by simp⟩
  one_mem' := ⟨1, 0, E.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    exact ⟨r + s, e + f, E.add_mem he hf, by simp only [map_add]; abel⟩
  neg_mem' := by
    rintro a ⟨r, e, he, rfl⟩
    exact ⟨-r, -e, E.neg_mem he, by simp only [map_neg]; abel⟩
  mul_mem' := by
    rintro a b ⟨r, e, he, rfl⟩ ⟨s, f, hf, rfl⟩
    refine ⟨r * s, (r • f + s • e) + e * f,
      E.add_mem (E.add_mem (E.smul_mem _ hf) (E.smul_mem _ he)) (hE e he f hf), ?_⟩
    simp only [map_mul, map_add, Algebra.smul_def]
    ring

noncomputable def RjE (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (R × T) where
  carrier := {p | p.2 - algebraMap R T p.1 ∈ E}
  zero_mem' := by
    show (0 : R × T).2 - algebraMap R T (0 : R × T).1 ∈ E
    simp
  one_mem' := by
    show (1 : R × T).2 - algebraMap R T (1 : R × T).1 ∈ E
    simp
  add_mem' := by
    intro a b ha hb
    have ha' : a.2 - algebraMap R T a.1 ∈ E := ha
    have hb' : b.2 - algebraMap R T b.1 ∈ E := hb
    show (a + b).2 - algebraMap R T (a + b).1 ∈ E
    have key : (a + b).2 - algebraMap R T (a + b).1
        = (a.2 - algebraMap R T a.1) + (b.2 - algebraMap R T b.1) := by
      show a.2 + b.2 - algebraMap R T (a.1 + b.1)
        = (a.2 - algebraMap R T a.1) + (b.2 - algebraMap R T b.1)
      rw [map_add]
      abel
    rw [key]
    exact E.add_mem ha' hb'
  neg_mem' := by
    intro a ha
    have ha' : a.2 - algebraMap R T a.1 ∈ E := ha
    show (-a).2 - algebraMap R T (-a).1 ∈ E
    have key : (-a).2 - algebraMap R T (-a).1
        = -(a.2 - algebraMap R T a.1) := by
      show -a.2 - algebraMap R T (-a.1) = -(a.2 - algebraMap R T a.1)
      rw [map_neg]
      abel
    rw [key]
    exact E.neg_mem ha'
  mul_mem' := by
    intro a b ha hb
    have ha' : a.2 - algebraMap R T a.1 ∈ E := ha
    have hb' : b.2 - algebraMap R T b.1 ∈ E := hb
    show (a * b).2 - algebraMap R T (a * b).1 ∈ E
    have key : (a * b).2 - algebraMap R T (a * b).1
        = algebraMap R T a.1 * (b.2 - algebraMap R T b.1)
          + (a.2 - algebraMap R T a.1) * algebraMap R T b.1
          + (a.2 - algebraMap R T a.1) * (b.2 - algebraMap R T b.1) := by
      show a.2 * b.2 - algebraMap R T (a.1 * b.1)
        = algebraMap R T a.1 * (b.2 - algebraMap R T b.1)
          + (a.2 - algebraMap R T a.1) * algebraMap R T b.1
          + (a.2 - algebraMap R T a.1) * (b.2 - algebraMap R T b.1)
      rw [map_mul]
      ring
    rw [key]
    have h1 : algebraMap R T a.1 * (b.2 - algebraMap R T b.1) ∈ E := by
      rw [← Algebra.smul_def]
      exact E.smul_mem _ hb'
    have h2 : (a.2 - algebraMap R T a.1) * algebraMap R T b.1 ∈ E := by
      rw [mul_comm, ← Algebra.smul_def]
      exact E.smul_mem _ ha'
    exact E.add_mem (E.add_mem h1 h2) (hE _ ha' _ hb')

noncomputable def RpEprod (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) : Subring (R × T) :=
  Subring.prod (⊤ : Subring R) (RpE R T E hE)

noncomputable def u'hom (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    RjE R T E hE →+* RpEprod R T E hE :=
  Subring.inclusion (by
    intro p hp
    have hp' : p.2 - algebraMap R T p.1 ∈ E := hp
    refine ⟨trivial, p.1, p.2 - algebraMap R T p.1, hp', ?_⟩
    simp)

noncomputable def v'hom (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    RjE R T E hE →+* R :=
  (RingHom.fst R T).comp (RjE R T E hE).subtype

noncomputable def O1C (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    Ideal (RpEprod R T E hE) :=
  RingHom.ker ((RingHom.fst R T).comp (RpEprod R T E hE).subtype)

noncomputable def O1B (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    Ideal (RjE R T E hE) :=
  RingHom.ker (v'hom R T E hE)

noncomputable def alphamap (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    PrimeSpectrum (RpEprod R T E hE) → PrimeSpectrum (RjE R T E hE) :=
  PrimeSpectrum.comap (u'hom R T E hE)

noncomputable def betamap (R T : Type) [CommRing R] [CommRing T] [Algebra R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E) :
    PrimeSpectrum R → PrimeSpectrum (RjE R T E hE) :=
  PrimeSpectrum.comap (v'hom R T E hE)

def claim_1 : Prop :=
  ∀ (R T : Type) [CommRing R] [CommRing T] [Algebra R T] [IsFractionRing R T]
    (E : Submodule R T) (hE : ∀ e ∈ E, ∀ f ∈ E, e * f ∈ E),
    Function.Surjective (alphamap R T E hE)
    ∧ (∃ h : {q : PrimeSpectrum (RpEprod R T E hE) //
          q ∉ PrimeSpectrum.zeroLocus ((O1C R T E hE : Ideal (RpEprod R T E hE)) : Set (RpEprod R T E hE))} ≃ₜ
        {p : PrimeSpectrum (RjE R T E hE) //
          p ∉ PrimeSpectrum.zeroLocus ((O1B R T E hE : Ideal (RjE R T E hE)) : Set (RjE R T E hE))},
        ∀ q, (h q).val = alphamap R T E hE q.val)
      ∧ (∀ Q : PrimeSpectrum (RpEprod R T E hE),
          Q ∉ PrimeSpectrum.zeroLocus ((O1C R T E hE : Ideal (RpEprod R T E hE)) : Set (RpEprod R T E hE)) →
          ∃ e : Localization.AtPrime (alphamap R T E hE Q).asIdeal ≃+*
              Localization.AtPrime Q.asIdeal,
            ∀ b : RjE R T E hE,
              e (algebraMap _ _ b) = algebraMap _ _ (u'hom R T E hE b))
    ∧ (∃ h : PrimeSpectrum R ≃ₜ
        {p : PrimeSpectrum (RjE R T E hE) //
          p ∈ PrimeSpectrum.zeroLocus ((O1B R T E hE : Ideal (RjE R T E hE)) : Set (RjE R T E hE))},
        ∀ x, (h x).val = betamap R T E hE x)
      ∧ (∀ p : PrimeSpectrum (RjE R T E hE),
          p ∈ PrimeSpectrum.zeroLocus ((O1B R T E hE : Ideal (RjE R T E hE)) : Set (RjE R T E hE)) →
          ∃ e : (RjE R T E hE ⧸ p.asIdeal) ≃+*
              (R ⧸ Ideal.map (v'hom R T E hE) p.asIdeal),
            ∀ b : RjE R T E hE,
              e (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (v'hom R T E hE b))

end Audit.A3549s18
