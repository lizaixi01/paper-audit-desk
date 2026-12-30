import Mathlib
import Audit.A3549
import Audit.A3549s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s14

open Audit.A3549 Audit.A3549s14
variable {R S : Type} [CommRing R] [CommRing S]

-- The target localization also has the universal property over the source.
private theorem along {P : Ideal R} [P.IsPrime] {Q : Ideal S} [Q.IsPrime]
    (f : R →+* S) (hs : Function.Surjective f) (h : P = Q.comap f)
    (hk : ∃ a : R, a ∉ P ∧ ∀ x, f x = 0 → a * x = 0) :
    localizationAlong P Q f := by
  let L := Localization.AtPrime Q
  letI : Algebra R L := ((algebraMap S L).comp f).toAlgebra
  have hc (a : R) : a ∈ P.primeCompl ↔ f a ∈ Q.primeCompl := by
    change a ∉ P ↔ f a ∉ Q
    rw [h]
    rfl
  letI : IsLocalization P.primeCompl L := by
    refine ⟨⟨?_,?_,?_⟩⟩
    · intro r
      exact IsLocalization.map_units L (⟨f r.val, (hc _).mp r.property⟩ : Q.primeCompl)
    · intro z
      obtain ⟨⟨r,s⟩,he⟩ := IsLocalization.surj Q.primeCompl z
      obtain ⟨u,hu⟩ := hs r
      obtain ⟨v,hv⟩ := hs s
      refine ⟨(u,⟨v,(hc v).mpr (hv.symm ▸ s.property)⟩), ?_⟩
      change z * algebraMap S L (f v) = algebraMap S L (f u)
      rw [hu,hv]
      exact he
    · intro u v he
      obtain ⟨a,ha,hk'⟩ := hk
      obtain ⟨s,hs'⟩ := (IsLocalization.eq_iff_exists Q.primeCompl L
        (x := f u) (y := f v)).mp he
      obtain ⟨b,hb⟩ := hs s
      have hb' := (hc b).mpr (show f b ∈ Q.primeCompl by rw [hb]; exact s.property)
      refine ⟨(⟨a,ha⟩ : P.primeCompl) * ⟨b,hb'⟩, ?_⟩
      have hz := hk' (b * u - b * v) (by rw [map_sub,map_mul,map_mul,hb,hs',sub_self])
      rw [mul_sub, ← mul_assoc, ← mul_assoc, sub_eq_zero] at hz
      exact hz
  let e := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) L
  exact ⟨e.toRingEquiv,fun a => e.commutes a⟩

private theorem quotientAlong {P : Ideal R} {Q : Ideal S} (f : R →+* S)
    (hs : Function.Surjective f) (h : P = Q.comap f) :
    ∃ e : (R ⧸ P) ≃+* (S ⧸ Q), ∀ x, e (Ideal.Quotient.mk P x) = Ideal.Quotient.mk Q (f x) := by
  let g := (Ideal.Quotient.mk Q).comp f
  have hk : P = RingHom.ker g := by
    rw [h]
    ext x
    change (f x ∈ Q ↔ Ideal.Quotient.mk Q (f x) = 0)
    exact Ideal.Quotient.eq_zero_iff_mem.symm
  clear h
  subst P
  exact ⟨RingHom.quotientKerEquivOfSurjective (f := g) (Ideal.Quotient.mk_surjective.comp hs), fun _ => rfl⟩

private theorem firstOn (I : Ideal R) : Function.Surjective (firstProj I) :=
  fun a => ⟨diagonal I a,rfl⟩

private theorem secondOn (I : Ideal R) : Function.Surjective (secondProj I) :=
  fun a => ⟨diagonal I a,rfl⟩

private theorem sndLoc (P : Ideal R) [P.IsPrime] :
    localizationAlong (P.comap (RingHom.snd R R)) P (RingHom.snd R R) := by
  refine along _ (fun x => ⟨(0,x),rfl⟩) rfl ⟨(0,1),?_,?_⟩
  · exact (show (1:R) ∉ P from (inferInstance : P.IsPrime).one_notMem)
  · intro x hx
    exact Prod.ext (zero_mul _) ((one_mul x.2).trans hx)

private theorem inclLoc (I P : Ideal R) [P.IsPrime] (Q : Ideal (duplication I)) [Q.IsPrime]
    (hq : Q = P.comap (secondProj I)) (hk : ¬ RingHom.ker (firstProj I) ≤ Q) :
    localizationAlong Q (P.comap (RingHom.snd R R)) (duplication I).subtype := by
  obtain ⟨a,ha,hna⟩ := Set.not_subset.mp hk
  have h : localizationAlong Q P (secondProj I) := by
    refine along _ (secondOn I) hq ⟨a,hna,fun x hx => Subtype.ext (Prod.ext ?_ ?_)⟩
    · change a.val.1 * x.val.1 = 0
      rw [show a.val.1 = 0 from ha,zero_mul]
    · change a.val.2 * x.val.2 = 0
      rw [show x.val.2 = 0 from hx,mul_zero]
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := sndLoc P
  refine ⟨e.trans f.symm,fun x => f.injective ?_⟩
  rw [RingEquiv.trans_apply,f.apply_symm_apply,he,hf]
  rfl

private def oldAbove (I : Ideal R) (A : Subring (R × R)) (d : R →+* A)
    (P : Ideal R) [P.IsPrime] : Prop :=
  let a := P.comap ((RingHom.fst R R).comp A.subtype)
  let b := (Ideal.prod (⊤ : Ideal R) P).comap A.subtype
  letI : a.IsPrime := Ideal.IsPrime.comap _
  letI : b.IsPrime := Ideal.IsPrime.comap _
  (∀ Q : Ideal (A),
        (Q.IsPrime ∧ Ideal.comap d Q = P) ↔ (Q = a ∨ Q = b)) ∧
      (I ≤ P →
        a = b ∧
        a = (a ⊓ b) ∧
        (a ⊓ b) = (P.map d).radical ∧
        Nonempty (P.ResidueField ≃+* (a).ResidueField)) ∧
      (¬ I ≤ P →
        a ≠ b ∧
        (a ⊓ b) = (P.map d).radical ∧
        Nonempty (P.ResidueField ≃+* (a).ResidueField) ∧
        Nonempty (P.ResidueField ≃+* (b).ResidueField)) ∧
      (P.IsMaximal → (a).IsMaximal ∧ (b).IsMaximal)

private def oldLocal (A : Subring (R × R)) (d : R →+* A) : Prop :=
  (∀ [IsLocalRing R],
      let a := (IsLocalRing.maximalIdeal R).comap ((RingHom.fst R R).comp A.subtype)
      let b := (Ideal.prod (⊤ : Ideal R) (IsLocalRing.maximalIdeal R)).comap A.subtype
      ∃ hloc : IsLocalRing (A),
        @IsLocalRing.maximalIdeal (A) _ hloc = (a ⊓ b) ∧
        (a ⊓ b) = ((IsLocalRing.maximalIdeal R).map d).radical ∧
        (a ⊓ b) = a)

private def oldBelow (I : Ideal R) (A : Subring (R × R)) (d : R →+* A)
    (Q : Ideal A) [Q.IsPrime] : Prop :=
  let f := (RingHom.fst R R).comp A.subtype
  (¬ RingHom.ker f ≤ Q →
        let P : Ideal R := Ideal.comap d Q
        have : P.IsPrime := Ideal.IsPrime.comap d
        have : (Ideal.prod (⊤ : Ideal R) P).IsPrime := Ideal.isPrime_ideal_prod_top'
        (∃! Qbar : Ideal (R × R), Qbar.IsPrime ∧ Ideal.comap (A.subtype) Qbar = Q) ∧
        Ideal.comap (A.subtype) (Ideal.prod ⊤ P) = Q ∧
        ¬ I ≤ P ∧
        (P.comap f) ≠ ((Ideal.prod (⊤ : Ideal R) P).comap A.subtype) ∧
        Q = ((Ideal.prod (⊤ : Ideal R) P).comap A.subtype) ∧
        (Q : Set (A)) =
          {x : A | ∃ p ∈ P, ∃ i ∈ I, x.1.1 = p + i ∧ x.1.2 = p} ∧
        Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime (Ideal.prod (⊤ : Ideal R) P)) ∧
        Nonempty (Localization.AtPrime (Ideal.prod (⊤ : Ideal R) P) ≃+* Localization.AtPrime P) ∧
        Nonempty (Q.ResidueField ≃+* P.ResidueField)) ∧
      (RingHom.ker f ≤ Q →
        (∃! P : Ideal R, P.IsPrime ∧ Q = Ideal.comap (f) P) ∧
        ∀ (P : Ideal R) [P.IsPrime], Q = Ideal.comap (f) P →
          P = Ideal.map (f) Q ∧
          (I ≤ P → Q = (P.comap f) ∧ (P.comap f) = ((Ideal.prod (⊤ : Ideal R) P).comap A.subtype)) ∧
          (¬ I ≤ P → Q = (P.comap f) ∧ (P.comap f) ≠ ((Ideal.prod (⊤ : Ideal R) P).comap A.subtype)) ∧
          (Q : Set (A)) =
            {x : A | ∃ p ∈ P, ∃ i ∈ I, x.1.1 = p ∧ x.1.2 = p + i} ∧
          Nonempty ((A ⧸ Q) ≃+* (R ⧸ P)) ∧
          Nonempty (Q.ResidueField ≃+* P.ResidueField))

private def oldAll (I : Ideal R) (A : Subring (R × R)) (d : R →+* A) : Prop :=
  (∀ (P : Ideal R) [P.IsPrime], oldAbove I A d P) ∧ oldLocal A d ∧
  (IsReduced R ↔ IsReduced A) ∧ (∀ (Q : Ideal A) [Q.IsPrime], oldBelow I A d Q)

private theorem align (I : Ideal R) :
    oldAll I (RJoinI R I) (deltaI R I) ↔ oldAll I (duplication I) (diagonal I) := by
  have move (A B : Subring (R × R)) (d : R →+* A) (e : R →+* B)
      (h : A = B) (he : ∀ r, (d r).val = (e r).val) :
      oldAll I A d ↔ oldAll I B e := by
    subst B
    rw [show d = e from RingHom.ext fun x => Subtype.ext (he x)]
  refine move _ _ _ _ ?_ (fun _ => rfl)
  ext p
  change (∃ r : R, ∃ i ∈ I, p.1 = r ∧ p.2 = r + i) ↔ p.2 - p.1 ∈ I
  constructor
  · rintro ⟨r, i, hi, h, k⟩
    rw [h,k,add_sub_cancel_left]
    exact hi
  · intro u
    exact ⟨p.1, p.2-p.1, u, rfl, by abel⟩

private theorem rightId (P : Ideal R) :
    (Ideal.prod (⊤ : Ideal R) P) = P.comap (RingHom.snd R R) := by
  ext a
  rw [Ideal.mem_prod]
  exact and_iff_right Submodule.mem_top

private theorem rightComap (I P : Ideal R) :
    (Ideal.prod (⊤ : Ideal R) P).comap (duplication I).subtype =
      P.comap (secondProj I) := by
  rw [rightId,Ideal.comap_comap]
  rfl

private theorem above (I P : Ideal R) [P.IsPrime] :
    oldAbove I (duplication I) (diagonal I) P ↔ primesAbove I P := by
  dsimp only [oldAbove, primesAbove]
  simp only [rightComap]
  let e₂ := Ideal.residueFieldRingEquiv
    ((Ideal.prod (⊤ : Ideal R) P).comap (duplication I).subtype)
    (P.comap (secondProj I)) (RingEquiv.refl _) (by
       rw [rightComap]
       rfl)
  constructor
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,fun h => ?_,fun h => ?_,d⟩
    · obtain ⟨e,f,g,k⟩ := b h
      exact ⟨e,e.symm.trans f,g,k⟩
    · obtain ⟨e,f,⟨g⟩,⟨k⟩⟩ := c h
      exact ⟨e,f,⟨g⟩,⟨g.symm.trans (k.trans e₂)⟩⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,fun h => ?_,fun h => ?_,d⟩
    · obtain ⟨e,f,g,k⟩ := b h
      exact ⟨e,e.trans f,g,k⟩
    · obtain ⟨e,f,⟨g⟩,⟨k⟩⟩ := c h
      exact ⟨e,f,⟨g⟩,⟨g.trans (k.trans e₂.symm)⟩⟩

private theorem localCase (I : Ideal R) (ht : I ≠ ⊤)
    (hp : ∀ (P : Ideal R) [P.IsPrime], primesAbove I P) :
    oldLocal (duplication I) (diagonal I) ↔ localDuplication I := by
  constructor
  · intro h hr
    obtain ⟨m,a,b,c⟩ := h
    exact ⟨m,a.trans b,a.trans c⟩
  · intro h hr
    obtain ⟨m,a,b⟩ := h hr
    have e := ((hp (IsLocalRing.maximalIdeal R)).2.1 (IsLocalRing.le_maximalIdeal ht)).1
    let J := IsLocalRing.maximalIdeal R
    have hJ : J.comap (firstProj I) ⊓
        (Ideal.prod (⊤ : Ideal R) J).comap (duplication I).subtype = J.comap (firstProj I) := by
      rw [rightComap,← e,inf_idem]
    exact ⟨m,b.trans hJ.symm,hJ.trans (b.symm.trans a),hJ⟩

private theorem recover (I P : Ideal R) (Q : Ideal (duplication I))
    (h : Q = P.comap (firstProj I)) : P = Q.comap (diagonal I) := by
  rw [h]
  rfl

private theorem fstSet (I P : Ideal R) (Q : Ideal (duplication I))
    (h : Q = P.comap (firstProj I)) :
    (Q : Set (duplication I)) = {x | ∃ p ∈ P, ∃ i ∈ I, x.1.1 = p ∧ x.1.2 = p+i} := by
  rw [h]
  ext x
  change x.val.1 ∈ P ↔ _
  constructor
  · exact fun u => ⟨_,u,x.val.2-x.val.1,x.property,rfl,by abel⟩
  · rintro ⟨p,hp,i,_,e,_⟩
    rwa [e]

private theorem sndSet (I P : Ideal R) (Q : Ideal (duplication I))
    (h : Q = P.comap (secondProj I)) :
    (Q : Set (duplication I)) = {x | ∃ p ∈ P, ∃ i ∈ I, x.1.1 = p+i ∧ x.1.2 = p} := by
  rw [h]
  ext x
  change x.val.2 ∈ P ↔ _
  constructor
  · have he : x.val.2 - x.val.1 ∈ I := x.property
    exact fun u => ⟨_,u,_,I.neg_mem he,by abel,rfl⟩
  · rintro ⟨p,hp,i,_,_,e⟩
    rwa [e]

private theorem chooseLoc {A B : Type} [CommRing A] [CommRing B] {Q : Ideal A} [Q.IsPrime]
    {T U : Ideal B} [T.IsPrime] [U.IsPrime] (h : T = U)
    {P : Ideal R} [P.IsPrime] (e : Localization.AtPrime Q ≃+* Localization.AtPrime U)
    (f : Localization.AtPrime U ≃+* Localization.AtPrime P) :
    Nonempty (Localization.AtPrime Q ≃+* Localization.AtPrime T) ∧
      Nonempty (Localization.AtPrime T ≃+* Localization.AtPrime P) := by
  subst T
  exact ⟨⟨e⟩,⟨f⟩⟩

private theorem below (I : Ideal R) (Q : Ideal (duplication I)) [Q.IsPrime] :
    oldBelow I (duplication I) (diagonal I) Q ↔ primesBelow I Q := by
  let P := Q.comap (diagonal I)
  letI : P.IsPrime := Ideal.IsPrime.comap _
  dsimp only [oldBelow,primesBelow]
  simp only [rightComap]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro hk
      obtain ⟨u,v,n,e,hq,_,_,_,k⟩ := a hk
      exact ⟨u,v,n,e,hq,inclLoc I P Q hq hk,sndLoc P,k⟩
    · intro hk
      obtain ⟨u,v⟩ := b hk
      have hq : Q = P.comap (firstProj I) := by
        obtain ⟨J,⟨_,hj⟩,_⟩ := u
        exact hj.trans (congrArg (Ideal.comap (firstProj I)) (recover I J Q hj))
      obtain ⟨_,c,d,_,_,k⟩ := v P hq
      exact ⟨u,c,d,quotientAlong _ (firstOn I) hq,k⟩
  · rintro ⟨a,b⟩
    constructor
    · intro hk
      obtain ⟨u,v,n,e,hq,⟨l,_⟩,⟨r,_⟩,k⟩ := a hk
      obtain ⟨sl,sr⟩ := chooseLoc (Q := Q) (P := P) (rightId P) l r
      exact ⟨u,v,n,e,hq,sndSet I P Q hq,sl,sr,k⟩
    · intro hk
      obtain ⟨u,c,d,⟨e,_⟩,k⟩ := b hk
      refine ⟨u,fun J _ hj => ?_⟩
      have ej : J = P := recover I J Q hj
      subst J
      refine ⟨?_,c,d,fstSet I P Q hj,⟨e⟩,k⟩
      exact (Ideal.map_comap_of_surjective _ (firstOn I) P).symm.trans
        (congrArg (Ideal.map (firstProj I)) hj.symm)

-- For I = 0 the two projections coincide and are inverse to the diagonal.
variable (R : Type) [CommRing R]

private theorem botCoords (x : duplication (⊥ : Ideal R)) : x.val.2 = x.val.1 :=
  sub_eq_zero.mp (show x.val.2 - x.val.1 = 0 from x.property)

private theorem botBack (x : duplication (⊥ : Ideal R)) :
    diagonal (⊥ : Ideal R) (firstProj ⊥ x) = x :=
  Subtype.ext (Prod.ext rfl (botCoords R x).symm)

private theorem botOn : Function.Surjective (diagonal (⊥ : Ideal R)) :=
  fun x => ⟨_,botBack R x⟩

private noncomputable def botIso : duplication (⊥ : Ideal R) ≃+* R :=
  RingEquiv.ofBijective (firstProj (⊥ : Ideal R))
    ⟨(show Function.LeftInverse (diagonal (⊥ : Ideal R)) (firstProj ⊥) from botBack R).injective,
     firstOn ⊥⟩

private theorem botSame (P : Ideal R) :
    P.comap (firstProj (⊥ : Ideal R)) = P.comap (secondProj ⊥) := by
  have e : firstProj (⊥ : Ideal R) = secondProj ⊥ := RingHom.ext fun x => (botCoords R x).symm
  rw [e]

private theorem botRad (P : Ideal R) [P.IsPrime] :
    (P.map (diagonal (⊥ : Ideal R))).radical = P.comap (firstProj ⊥) := by
  let Q := P.comap (firstProj (⊥ : Ideal R))
  have h : Q.comap (diagonal ⊥) = P := rfl
  have he : P.map (diagonal ⊥) = Q :=
    (congrArg (Ideal.map (diagonal (⊥ : Ideal R))) h.symm).trans
      (Ideal.map_comap_of_surjective _ (botOn R) Q)
  rw [he]
  exact (inferInstance : Q.IsPrime).radical

private theorem botContraction (Q : Ideal (duplication (⊥ : Ideal R))) :
    Q = (Q.comap (diagonal ⊥)).comap (firstProj ⊥) := by
  ext x
  change x ∈ Q ↔ diagonal (⊥ : Ideal R) (firstProj ⊥ x) ∈ Q
  rw [botBack]

private theorem botAbove (P : Ideal R) [P.IsPrime] : primesAbove ⊥ P := by
  refine ⟨fun Q => ?_,fun _ => ?_,fun h => (h bot_le).elim,fun h => ?_⟩
  · constructor
    · rintro ⟨_,e⟩
      exact Or.inl ((botContraction R Q).trans (congrArg (Ideal.comap (firstProj ⊥)) e))
    · intro h
      have e : Q = P.comap (firstProj ⊥) := h.elim id fun v => v.trans (botSame R P).symm
      subst Q
      exact ⟨Ideal.IsPrime.comap _,rfl⟩
  · have e := botSame R P
    refine ⟨e,?_,?_,⟨(Ideal.residueFieldRingEquiv (P.comap (firstProj ⊥)) P (botIso R) rfl).symm⟩⟩
    · rw [e,inf_idem]
    · rw [botRad,← e,inf_idem]
  · exact ⟨Ideal.comap_isMaximal_of_surjective _ (firstOn ⊥),
      Ideal.comap_isMaximal_of_surjective _ (secondOn ⊥)⟩

private theorem botBelow (Q : Ideal (duplication (⊥ : Ideal R))) [Q.IsPrime] :
    primesBelow ⊥ Q := by
  let P := Q.comap (diagonal ⊥)
  letI : P.IsPrime := Ideal.IsPrime.comap _
  have hq : Q = P.comap (firstProj ⊥) := botContraction R Q
  have hk : RingHom.ker (firstProj (⊥ : Ideal R)) ≤ Q := by
    intro x hx
    have e : x = 0 := (botIso R).injective (by rw [map_zero]; exact hx)
    rw [e]
    exact Q.zero_mem
  refine ⟨fun h => (h hk).elim, fun _ => ?_⟩
  exact ⟨⟨P,⟨inferInstance,hq⟩,fun J hJ => recover ⊥ J Q hJ.2⟩,fun _ => ⟨hq,botSame R P⟩,
    fun h => (h bot_le).elim,quotientAlong _ (firstOn ⊥) hq,
    ⟨Ideal.residueFieldRingEquiv Q P (botIso R) hq⟩⟩

private theorem botLocal : localDuplication (⊥ : Ideal R) := by
  intro h
  letI : IsLocalRing (duplication (⊥ : Ideal R)) := IsLocalRing.of_surjective' _ (botOn R)
  have t : IsLocalRing.maximalIdeal (duplication (⊥ : Ideal R)) =
      (IsLocalRing.maximalIdeal R).comap (firstProj ⊥) :=
    (IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective (firstProj (⊥ : Ideal R))
      (firstOn ⊥) (K := IsLocalRing.maximalIdeal R))).symm
  exact ⟨inferInstance,t.trans (botRad R _).symm,t⟩

private theorem botReduced : IsReduced R ↔ IsReduced (duplication (⊥ : Ideal R)) :=
  ⟨fun _ => isReduced_of_injective (botIso R) (botIso R).injective,
    fun _ => isReduced_of_injective (botIso R).symm (botIso R).symm.injective⟩

theorem solution : Audit.A3549.claim_14 ↔ Audit.A3549s14.claim_1 := by
  constructor
  · intro h A _ I ht
    by_cases hb : I = ⊥
    · subst I
      exact ⟨botAbove A,botLocal A,botReduced A,botBelow A⟩
    obtain ⟨a,b,c,d⟩ := (align I).mp (h A I hb ht)
    have u : ∀ (P : Ideal A) [P.IsPrime], primesAbove I P :=
      fun P _ => (above I P).mp (a P)
    exact ⟨u,(localCase I ht u).mp b,c,fun Q _ => (below I Q).mp (d Q)⟩
  · intro h A _ I _ ht
    obtain ⟨a,b,c,d⟩ := h A I ht
    exact (align I).mpr ⟨fun P _ => (above I P).mpr (a P), (localCase I ht a).mpr b,
      c,fun Q _ => (below I Q).mpr (d Q)⟩

end Sub.S3549s14
