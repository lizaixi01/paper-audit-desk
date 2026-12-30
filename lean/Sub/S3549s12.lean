import Mathlib
import Audit.A3549
import Audit.A3549s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s12

open Audit.A3549 Audit.A3549s12
open scoped nonZeroDivisors
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

-- Change the base ring by a compatible isomorphism, keeping the ambient pair fixed.
private theorem regMap (e : R ≃+* S) (a : R) (ha : a ∈ R⁰) : e a ∈ S⁰ := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => e.symm.injective ?_
  apply_fun e.symm at hx
  rw [map_mul, e.symm_apply_apply, map_zero] at hx
  rw [map_zero]
  exact mem_nonZeroDivisors_iff_right.mp ha _ hx

private theorem almostMap (f : R →+* T) (g : S →+* T) (e : R ≃+* S)
    (h : ∀ a, g (e a) = f a) (x : T) :
    almostIntegralOver f x → almostIntegralOver g x := by
  rintro ⟨d, hd, hd'⟩
  refine ⟨e d, regMap e d hd, fun n => ?_⟩
  obtain ⟨a, ha⟩ := hd' n
  exact ⟨e a, by rw [h, h, ha]⟩

private theorem almostEquiv (f : R →+* T) (g : S →+* T) (e : R ≃+* S)
    (h : ∀ a, g (e a) = f a) (x : T) :
    almostIntegralOver f x ↔ almostIntegralOver g x :=
  ⟨almostMap f g e h x, almostMap g f e.symm (fun b => by rw [← h, e.apply_symm_apply]) x⟩

private theorem almostClosure [Algebra R T] (x : T) :
    x ∈ (completeIntegralClosure R T).toSubring ↔ almostIntegralOver (algebraMap R T) x := by
  change (∃ r ∈ R⁰, ∀ n : ℕ, r • x ^ n ∈ (algebraMap R T).range) ↔ _
  simp only [almostIntegralOver, Algebra.smul_def, RingHom.mem_range, eq_comm]

private theorem fracEquiv [Algebra R T] [Algebra S T] (e : R ≃+* S)
    (h : ∀ a, algebraMap S T (e a) = algebraMap R T a) :
    IsFractionRing R T ↔ IsFractionRing S T := by
  constructor
  · intro hR
    exact IsFractionRing.of_ringEquiv_left e.symm (fun a => by rw [← h, e.apply_symm_apply])
  · intro hS
    exact IsFractionRing.of_ringEquiv_left e fun a => (h a).symm

private theorem noethEquiv (e : R ≃+* S) : IsNoetherianRing R ↔ IsNoetherianRing S :=
  ⟨fun _ => isNoetherianRing_of_ringEquiv R e, fun _ => isNoetherianRing_of_ringEquiv S e.symm⟩

private noncomputable def imageEquiv (f : R →+* T) (B : Subring T)
    (hi : Function.Injective f) (hr : ∀ z, z ∈ B ↔ ∃ a, f a = z) : R ≃+* B :=
  RingEquiv.ofBijective (f.codRestrict B fun a => (hr _).mpr ⟨a,rfl⟩) (by
    constructor
    · intro a b hab
      apply hi
      exact congrArg (fun x : B => (x : T)) hab
    · intro b
      obtain ⟨a,ha⟩ := (hr b).mp b.property
      exact ⟨a, Subtype.ext ha⟩)

private abbrev pp (R : Type) [CommRing R] :=
  (algebraMap R (TotalRing R)).prodMap (algebraMap R (TotalRing R))

private theorem ppInj (R : Type) [CommRing R] : Function.Injective (pp R) := by
  intro a b h
  exact Prod.ext (IsFractionRing.injective R (TotalRing R) (congrArg Prod.fst h))
    (IsFractionRing.injective R (TotalRing R) (congrArg Prod.snd h))

private theorem same (I : Ideal R) : RJoinI R I = amalgamated I := by
  ext x
  change (∃ a b : R, b ∈ I ∧ x.1 = a ∧ x.2 = a + b) ↔ x.2 - x.1 ∈ I
  constructor
  · rintro ⟨a,b,hb,h₁,h₂⟩
    rwa [h₁,h₂,add_sub_cancel_left]
  · exact fun h => ⟨_,_,h,rfl,by abel⟩

private noncomputable def eJoin (I : Ideal R) :
    amalgamated I ≃+* RJoinIInTR R I :=
  imageEquiv (inclusion I) _ ((ppInj R).comp Subtype.val_injective) (by
    intro z
    constructor
    · rintro ⟨r,i,hi,h₁,h₂⟩
      exact ⟨⟨(r,r+i),show r+i-r ∈ I by rwa [add_sub_cancel_left]⟩,Prod.ext h₁.symm h₂.symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x.val.1, x.val.2-x.val.1, x.property, rfl, by rw [add_sub_cancel]; rfl⟩)

private noncomputable def eDiag (R : Type) [CommRing R] :
    R ≃+* RDiagEInTR R :=
  imageEquiv (algebraMap R (TotalRing R × TotalRing R)) _
    (fun _ _ h => IsFractionRing.injective R (TotalRing R) (congrArg Prod.fst h)) (by
      intro z
      constructor
      · rintro ⟨r,h₁,h₂⟩
        exact ⟨r,Prod.ext h₁.symm h₂.symm⟩
      · rintro ⟨r,rfl⟩
        exact ⟨r,rfl,rfl⟩)

private noncomputable def eProd (R : Type) [CommRing R] :
    R × R ≃+* RProdRInTR R :=
  imageEquiv (pp R) _ (ppInj R) (by
    intro z
    constructor
    · rintro ⟨⟨a,ha⟩,b,hb⟩
      exact ⟨(a,b),Prod.ext ha hb⟩
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,b,rfl⟩)

private def oldCase (I : Ideal R) : Prop :=
    ringKrullDim (RJoinI R I) = ringKrullDim R ∧
    (IsNoetherianRing R ↔ IsNoetherianRing (RJoinI R I)) ∧
    ((integralClosure (RDiagEInTR R) (FractionRing R × FractionRing R)).toSubring =
      (integralClosure R (FractionRing R)).toSubring.prod
        (integralClosure R (FractionRing R)).toSubring ∧
     (integralClosure (RJoinIInTR R I) (FractionRing R × FractionRing R)).toSubring =
      (integralClosure R (FractionRing R)).toSubring.prod
        (integralClosure R (FractionRing R)).toSubring) ∧
    ((∃ e ∈ I, e ∈ nonZeroDivisors R) →
      IsFractionRing (RJoinIInTR R I) (FractionRing R × FractionRing R) ∧
      (completeIntegralClosure (RJoinIInTR R I) (FractionRing R × FractionRing R)).toSubring =
        (completeIntegralClosure R (FractionRing R)).toSubring.prod
          (completeIntegralClosure R (FractionRing R)).toSubring ∧
      (completeIntegralClosure (RProdRInTR R) (FractionRing R × FractionRing R)).toSubring =
        (completeIntegralClosure R (FractionRing R)).toSubring.prod
          (completeIntegralClosure R (FractionRing R)).toSubring)

private def newCase (I : Ideal R) : Prop :=
    let D := amalgamated I
    let K := TotalRing R
    letI : Algebra D (K × K) := (inclusion I).toAlgebra
    ringKrullDim D = ringKrullDim R ∧
    (IsNoetherianRing R ↔ IsNoetherianRing D) ∧
    (∀ x : K × K, let rhs := IsIntegral R x.1 ∧ IsIntegral R x.2
      (IsIntegral R x ↔ rhs) ∧ (IsIntegral D x ↔ rhs)) ∧
    ((∃ a ∈ I, a ∈ R⁰) → IsFractionRing D (K × K) ∧
      ∀ x : K × K, let rhs := almostIntegralOver (algebraMap R K) x.1 ∧
        almostIntegralOver (algebraMap R K) x.2
      (almostIntegralOver (inclusion I) x ↔ rhs) ∧
      (almostIntegralOver ((algebraMap R K).prodMap (algebraMap R K)) x ↔ rhs))

private theorem exactBridge (I : Ideal R) : oldCase I ↔ newCase I := by
  let K := TotalRing R
  let D := amalgamated I
  letI : Algebra D (K × K) := (inclusion I).toAlgebra
  have di : IsFractionRing (↥D) (K × K) ↔ IsFractionRing (RJoinIInTR R I) (K × K) :=
    fracEquiv (eJoin I) fun _ => rfl
  have h₀ (x : K × K) :
      (x ∈ (integralClosure (RDiagEInTR R) (K × K)).toSubring ↔
        x ∈ (integralClosure R K).toSubring.prod (integralClosure R K).toSubring) ↔
      (IsIntegral R x ↔ IsIntegral R x.1 ∧ IsIntegral R x.2) := by
    change (IsIntegral (RDiagEInTR R) x ↔ _) ↔ _
    rw [← (eDiag R).isIntegral_iff (S := K × K) rfl]
    rfl
  have h₁ (x : K × K) :
      (x ∈ (integralClosure (RJoinIInTR R I) (K × K)).toSubring ↔
        x ∈ (integralClosure R K).toSubring.prod (integralClosure R K).toSubring) ↔
      (IsIntegral D x ↔ IsIntegral R x.1 ∧ IsIntegral R x.2) := by
    change (IsIntegral (RJoinIInTR R I) x ↔ _) ↔ _
    rw [← (eJoin I).isIntegral_iff (S := K × K) rfl]
    rfl
  have h₂ (x : K × K) : x ∈ (completeIntegralClosure (RJoinIInTR R I) (K × K)).toSubring ↔
      almostIntegralOver (inclusion I) x :=
    (almostClosure x).trans (almostEquiv (inclusion I) _ (eJoin I) (fun _ => rfl) x).symm
  have h₃ (x : K × K) : x ∈ (completeIntegralClosure (RProdRInTR R) (K × K)).toSubring ↔
      almostIntegralOver (pp R) x :=
    (almostClosure x).trans (almostEquiv (pp R) _ (eProd R) (fun _ => rfl) x).symm
  have h₄ (x : K × K) :
      x ∈ (completeIntegralClosure R K).toSubring.prod (completeIntegralClosure R K).toSubring ↔
      almostIntegralOver (algebraMap R K) x.1 ∧ almostIntegralOver (algebraMap R K) x.2 :=
    and_congr (almostClosure x.1) (almostClosure x.2)
  unfold oldCase newCase
  rw [same I]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · rw [Subring.ext_iff, Subring.ext_iff, ← forall_and]
    exact forall_congr' fun x => and_congr (h₀ x) (h₁ x)
  · refine forall_congr' fun _ => and_congr di.symm ?_
    rw [Subring.ext_iff, Subring.ext_iff, ← forall_and]
    exact forall_congr' fun x => and_congr (iff_congr (h₂ x) (h₄ x)) (iff_congr (h₃ x) (h₄ x))

-- At zero the joined ring is just the diagonal, at the unit ideal it is the full square.
private noncomputable def botEq (R : Type) [CommRing R] :
    R ≃+* amalgamated (⊥ : Ideal R) :=
  imageEquiv ((RingHom.id R).prod (RingHom.id R)) _
    (fun _ _ h => congrArg Prod.fst h) (by
      intro z
      change z.2 - z.1 ∈ (⊥ : Ideal R) ↔ _
      rw [Submodule.mem_bot,sub_eq_zero]
      exact ⟨fun h => ⟨z.1,Prod.ext rfl h.symm⟩, by rintro ⟨a,rfl⟩; rfl⟩)

private noncomputable def topEq (R : Type) [CommRing R] :
    R × R ≃+* amalgamated (⊤ : Ideal R) :=
  imageEquiv (RingHom.id _) _ Function.injective_id (by
    intro z
    exact ⟨fun _ => ⟨z,rfl⟩,fun _ => show z.2 - z.1 ∈ (⊤ : Ideal R) from Submodule.mem_top⟩)

private theorem bottom (R : Type) [CommRing R] [Nontrivial R] :
    newCase (⊥ : Ideal R) := by
  let K := TotalRing R
  let D := amalgamated (⊥ : Ideal R)
  letI : Algebra D (K × K) := (inclusion (⊥ : Ideal R)).toAlgebra
  refine ⟨(botEq R).ringKrullDim.symm, noethEquiv (botEq R), fun x => ?_, ?_⟩
  · exact ⟨IsIntegral.pair_iff, ((botEq R).isIntegral_iff (S := K × K) rfl x).symm.trans
      IsIntegral.pair_iff⟩
  · rintro ⟨r,hr,hreg⟩
    rw [Submodule.mem_bot] at hr
    subst r
    exact (zero_notMem_nonZeroDivisors hreg).elim

private theorem dimSq (R : Type) [CommRing R] : ringKrullDim (R × R) = ringKrullDim R := by
  refine le_antisymm ?_ (ringKrullDim_le_of_surjective (RingHom.fst R R) Prod.fst_surjective)
  apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R (R × R)))
  intro p q hp
  letI : Algebra.IsIntegral R (R × R) :=
    Algebra.IsIntegral.of_finite _ _
  exact Ideal.IsIntegral.under_lt_under (R := R) (I := p.asIdeal) (J := q.asIdeal) hp

private theorem noethSq (R : Type) [CommRing R] : IsNoetherianRing R ↔ IsNoetherianRing (R × R) :=
  ⟨fun _ => inferInstance,fun _ => isNoetherianRing_of_surjective _ _ (RingHom.fst R R)
    Prod.fst_surjective⟩

private theorem prodReg (x : R × R) :
    x ∈ (R × R)⁰ ↔ x.1 ∈ R⁰ ∧ x.2 ∈ R⁰ := by
  simp only [mem_nonZeroDivisors_iff_right]
  constructor
  · intro h
    exact ⟨fun y hy => congrArg Prod.fst (h (y,0) (Prod.ext hy (zero_mul _))),
      fun y hy => congrArg Prod.snd (h (0,y) (Prod.ext (zero_mul _) hy))⟩
  · rintro ⟨h₁,h₂⟩ y hy
    exact Prod.ext (h₁ _ (congrArg Prod.fst hy)) (h₂ _ (congrArg Prod.snd hy))

private theorem fracProd (R : Type) [CommRing R] :
    letI := (pp R).toAlgebra
    IsFractionRing (R × R) (TotalRing R × TotalRing R) := by
  letI := (pp R).toAlgebra
  refine ⟨⟨?_,?_,?_⟩⟩
  · intro r
    obtain ⟨h₁,h₂⟩ := (prodReg r.val).mp r.property
    exact Prod.isUnit_iff.mpr
      ⟨IsLocalization.map_units (TotalRing R) (⟨_,h₁⟩ : R⁰),
       IsLocalization.map_units (TotalRing R) (⟨_,h₂⟩ : R⁰)⟩
  · intro z
    obtain ⟨⟨a,s⟩,ha⟩ := IsLocalization.surj R⁰ z.1
    obtain ⟨⟨b,t⟩,hb⟩ := IsLocalization.surj R⁰ z.2
    exact ⟨((a,b),⟨(s.val,t.val),(prodReg _).mpr ⟨s.property,t.property⟩⟩),Prod.ext ha hb⟩
  · intro a b h
    exact ⟨1,congrArg (fun y : R × R => (1 : R × R) * y) (ppInj R h)⟩

private theorem almostProd (R : Type) [CommRing R] (x : TotalRing R × TotalRing R) :
    almostIntegralOver (pp R) x ↔
      almostIntegralOver (algebraMap R (TotalRing R)) x.1 ∧
      almostIntegralOver (algebraMap R (TotalRing R)) x.2 := by
  constructor
  · rintro ⟨d, hd, hd'⟩
    obtain ⟨h₁,h₂⟩ := (prodReg d).mp hd
    refine ⟨⟨_,h₁,fun n => ?_⟩,⟨_,h₂,fun n => ?_⟩⟩
    · obtain ⟨a,ha⟩ := hd' n
      exact ⟨a.1,congrArg Prod.fst ha⟩
    · obtain ⟨a,ha⟩ := hd' n
      exact ⟨a.2,congrArg Prod.snd ha⟩
  · rintro ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩
    refine ⟨(a,b),(prodReg _).mpr ⟨ha,hb⟩,fun n => ?_⟩
    obtain ⟨u,hu⟩ := ha' n
    obtain ⟨v,hv⟩ := hb' n
    exact ⟨(u,v),Prod.ext hu hv⟩

private theorem integralProd (R : Type) [CommRing R] (x : TotalRing R × TotalRing R) :
    letI := (pp R).toAlgebra
    IsIntegral (R × R) x ↔ IsIntegral R x.1 ∧ IsIntegral R x.2 := by
  let K := TotalRing R
  letI := (pp R).toAlgebra
  constructor
  · intro hx
    exact ⟨IsIntegral.map_of_comp_eq (RingHom.fst R R) (RingHom.fst K K) rfl hx,
      IsIntegral.map_of_comp_eq (RingHom.snd R R) (RingHom.snd K K) rfl hx⟩
  · intro hx
    have h : IsIntegral R x := IsIntegral.pair_iff.mpr hx
    exact IsIntegral.map_of_comp_eq (algebraMap R (R × R)) (RingHom.id (K × K)) rfl h

private theorem top (R : Type) [CommRing R] : newCase (⊤ : Ideal R) := by
  let K := TotalRing R
  let D := amalgamated (⊤ : Ideal R)
  letI : Algebra D (K × K) := (inclusion (⊤ : Ideal R)).toAlgebra
  letI := (pp R).toAlgebra
  let e := topEq R
  refine ⟨e.ringKrullDim.symm.trans (dimSq R), (noethSq R).trans (noethEquiv e),
    fun x => ?_,fun _ => ⟨?_,fun x => ?_⟩⟩
  · exact ⟨IsIntegral.pair_iff, (e.isIntegral_iff (S := K × K) rfl x).symm.trans
      (integralProd R x)⟩
  · exact (fracEquiv (T := K × K) e (fun _ => rfl)).mp (fracProd R)
  · exact ⟨(almostEquiv (pp R) (inclusion (⊤ : Ideal R)) e (fun _ => rfl) x).symm.trans
      (almostProd R x),almostProd R x⟩

theorem solution : Audit.A3549.claim_12 ↔ Audit.A3549s12.claim_1 := by
  constructor
  · intro h R _ I
    change newCase I
    by_cases ht : I = ⊤
    · subst I
      exact top R
    by_cases hb : I = ⊥
    · subst I
      haveI : Nontrivial R := by
        by_contra hn
        letI := not_nontrivial_iff_subsingleton.mp hn
        exact ht (Subsingleton.elim _ _)
      exact bottom R
    exact (exactBridge I).mp (h R I hb ht)
  · intro h R _ I _ _
    exact (exactBridge I).mpr (h R I)

end Sub.S3549s12
