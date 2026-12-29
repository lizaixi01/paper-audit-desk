import Mathlib
import Audit.A3549
import Audit.A3549s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s18

open Audit.A3549 Audit.A3549s18

private theorem ontoQuot {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : Function.Surjective f) (I : Ideal A)
    (hi : RingHom.ker f ≤ I) :
    ∃ e : (A ⧸ I) ≃+* (B ⧸ Ideal.map f I),
      ∀ a, e (Ideal.Quotient.mk I a) = Ideal.Quotient.mk (Ideal.map f I) (f a) := by
  let g := (Ideal.Quotient.mk (Ideal.map f I)).comp f
  have hg : Function.Surjective g := (Ideal.Quotient.mk_surjective).comp hf
  have k : RingHom.ker g = I := by
    rw [RingHom.ker_eq_comap_bot] at hi
    calc
      RingHom.ker g = Ideal.comap f (Ideal.map f I) := by
        ext x
        rw [RingHom.mem_ker, Ideal.mem_comap]
        exact Ideal.Quotient.eq_zero_iff_mem
      _ = I := (Ideal.comap_map_of_surjective f hf I).trans (sup_eq_left.mpr hi)
  refine ⟨(Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective hg), ?_⟩
  intro a
  rw [RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,RingHom.quotientKerEquivOfSurjective_apply_mk]
  rfl

private theorem isoLocal {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal B) [I.IsPrime] :
    letI : (Ideal.comap f I).IsPrime := Ideal.IsPrime.comap f
    Function.Bijective (Localization.localRingHom (Ideal.comap f I) I f rfl) ↔
    ∃ e : Localization.AtPrime (Ideal.comap f I) ≃+* Localization.AtPrime I,
      ∀ a, e (algebraMap A _ a) = algebraMap B (Localization.AtPrime I) (f a) := by
  constructor
  · intro h
    exact ⟨RingEquiv.ofBijective _ h,Localization.localRingHom_to_map _ I f rfl⟩
  · rintro ⟨e, he⟩
    rw [Localization.localRingHom_unique _ I f rfl (j := e.toRingHom) he]
    exact e.bijective

private theorem homeoOn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Set X) (t : Set Y) (f : X → Y) :
    (∃ h : ∀ x ∈ s, f x ∈ t,
      IsHomeomorph (fun x : s => (⟨f x.1,h x.1 x.2⟩ : t))) ↔
    (∃ e : s ≃ₜ t, ∀ x, (e x).1 = f x.1) := by
  constructor
  · rintro ⟨h, p⟩
    exact ⟨p.homeomorph _,fun x => rfl⟩
  · rintro ⟨e,p⟩
    refine ⟨fun x hx => (p ⟨x,hx⟩) ▸ (e ⟨x,hx⟩).2, ?_⟩
    exact isHomeomorph_iff_exists_homeomorph.mpr ⟨e,funext fun x => Subtype.ext (p x)⟩

private theorem homeoTo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (t : Set Y) (f : X → Y) :
    (∃ h : ∀ x, f x ∈ t, IsHomeomorph (fun x => (⟨f x,h x⟩ : t))) ↔
    (∃ e : X ≃ₜ t, ∀ x, (e x).1 = f x) := by
  constructor
  · rintro ⟨h, p⟩
    exact ⟨p.homeomorph _,fun x => rfl⟩
  · rintro ⟨e,p⟩
    refine ⟨fun x => (p x) ▸ (e x).2, ?_⟩
    exact isHomeomorph_iff_exists_homeomorph.mpr ⟨e,funext fun x => Subtype.ext (p x)⟩

private def structured {A B : Type} [CommRing A] [CommRing B]
    (S : Subring (A × B)) (K : Ideal (A × B)) : Prop :=
  let u := S.subtype
  let v := (RingHom.fst A B).comp S.subtype
  let L := RingHom.ker v
  Function.Surjective (PrimeSpectrum.comap u) ∧
  (∃ e : {z : PrimeSpectrum (A × B) // z ∉ PrimeSpectrum.zeroLocus (K : Set (A × B))} ≃ₜ
    {y : PrimeSpectrum S // y ∉ PrimeSpectrum.zeroLocus (L : Set S)},
    ∀ x, (e x).1 = PrimeSpectrum.comap u x.1) ∧
  (∀ q : PrimeSpectrum (A × B), q ∉ PrimeSpectrum.zeroLocus (K : Set (A × B)) →
    ∃ e : Localization.AtPrime (PrimeSpectrum.comap u q).asIdeal ≃+*
          Localization.AtPrime q.asIdeal,
      ∀ a : S, e (algebraMap S _ a) =
        algebraMap (A × B) (Localization.AtPrime q.asIdeal) (u a)) ∧
  (∃ e : PrimeSpectrum A ≃ₜ {y : PrimeSpectrum S // y ∈ PrimeSpectrum.zeroLocus (L : Set S)},
    ∀ x, (e x).1 = PrimeSpectrum.comap v x) ∧
  (∀ q : PrimeSpectrum S, q ∈ PrimeSpectrum.zeroLocus (L : Set S) →
    ∃ iso : (S ⧸ q.asIdeal) ≃+* (A ⧸ Ideal.map v q.asIdeal),
      ∀ a, iso (Ideal.Quotient.mk q.asIdeal a) = Ideal.Quotient.mk (Ideal.map v q.asIdeal) (v a))

private theorem same (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (h : ∀ e ∈ E, ∀ f ∈ E, e*f ∈ E) :
    RJoinE R E h = RjoinSub R E h := by
  ext p
  change (∃ r : R, ∃ e ∈ E, p.1 = r ∧ p.2.1 = algebraMap R _ r + e) ↔
    ∃ e ∈ E, p.2.1 = algebraMap R _ p.1 + e
  constructor
  · rintro ⟨r,e,he,rfl,q⟩
    exact ⟨e,he,q⟩
  · rintro ⟨e,he,q⟩
    exact ⟨_,e,he,rfl,q⟩

theorem solution : Audit.A3549.claim_18 ↔ Audit.A3549s18.claim_1 := by
  unfold Audit.A3549.claim_18
  change _ ↔ ∀ (R : Type) [CommRing R] (E : Submodule R (FractionRing R))
    (h : ∀ e ∈ E, ∀ f ∈ E, e*f ∈ E),
    structured (RjoinSub R E h) (O1prod R E h)
  apply forall_congr'
  intro A
  apply forall_congr'
  intro inst
  apply forall_congr'
  intro E
  apply forall_congr'
  intro h
  rw [← same A E h]
  let K : Ideal (A × RPlusE A E h) := Ideal.prod (⊥ : Ideal A) (EIdealInRPlusE A E h)
  change _ ↔ structured (RJoinE A E h) K
  let L := O1E A E h
  let u := uPrimeE A E h
  let v := vPrimeE A E h
  have onto : Function.Surjective v := fun a => ⟨deltaE A E h a,rfl⟩
  have h1 := homeoOn {q | q ∉ PrimeSpectrum.zeroLocus (K : Set (A × RPlusE A E h))}
    {q | q ∉ PrimeSpectrum.zeroLocus (L : Set (RJoinE A E h))} (PrimeSpectrum.comap u)
  have h2 := homeoTo (PrimeSpectrum.zeroLocus (L : Set (RJoinE A E h))) (PrimeSpectrum.comap v)
  constructor
  · rintro ⟨p,⟨f,g⟩,m,_⟩
    refine ⟨p, h1.mp f, ?_, h2.mp m, ?_⟩
    · intro q x
      letI : q.asIdeal.IsPrime := q.isPrime
      exact (@isoLocal _ _ _ _ u q.asIdeal q.isPrime).mp (g q.asIdeal x)
    · intro q x
      exact ontoQuot v onto q.asIdeal x
  · rintro ⟨p,f,g,m,n⟩
    refine ⟨p,⟨h1.mpr f,?_⟩, h2.mpr m,?_⟩
    · intro Q iQ hQ
      exact (isoLocal u Q).mpr (g ⟨Q,iQ⟩ hQ)
    · intro Q iQ hQ
      obtain ⟨e,he⟩ := n ⟨Q,iQ⟩ hQ
      exact ⟨e⟩

end Sub.S3549s18
