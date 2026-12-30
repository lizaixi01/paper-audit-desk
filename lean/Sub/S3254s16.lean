import Mathlib
import Audit.A3254
import Audit.A3254s16

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3254s16

open Audit.A3254s16
open scoped Classical
universe u v
variable {F : Type u} {G : Type v} [Field F] [Field G]
private abbrev V (K : Type*) := K × K × K
private def plane (p : V F) := planeSet F p.1 p.2.1 p.2.2

private theorem plane_inj : Function.Injective (plane (F := F)) := by
  rintro ⟨a,s,t⟩ ⟨b,u,v⟩ h
  have h0 : (0,0,t) ∈ plane (b,u,v) := by rw [← h]; simp [plane,planeSet]
  have h1 : (1,0,s+t) ∈ plane (b,u,v) := by rw [← h]; simp [plane,planeSet]
  have h2 : (0,1,t-a) ∈ plane (b,u,v) := by rw [← h]; simp [plane,planeSet]
  simp [plane,planeSet] at h0 h1 h2
  subst v
  replace h1 := add_right_cancel h1
  have ab : b = a := by linear_combination h2
  simp [ab,h1]

private def pc (U : Set (V F)) := {p : V F × V F | p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ∈ plane p.2}
private def ec (U : Set (V F)) := {p : V F × V F | p.1 ∈ U ∧ p.2 ∈ U ∧
  p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2}

private theorem counts (A : Set F) (L : Set (F × F)) :
    (Sset F A L).ncard = (Rset F A L).ncard ∧
    Iplane F A L = (pc (Rset F A L)).ncard ∧ Eset F A L = ec (Rset F A L) := by
  have hs : Sset F A L = plane '' Rset F A L := by
    ext P
    constructor
    · rintro ⟨x,hx,st,hst,rfl⟩
      exact ⟨(x,st),⟨hx,hst⟩,rfl⟩
    · rintro ⟨⟨x,st⟩,⟨hx,hst⟩,rfl⟩
      exact ⟨x,hx,st,hst,rfl⟩
  refine ⟨?_,?_,?_⟩
  · rw [hs, Set.ncard_image_of_injective _ plane_inj]
  · let T := Prod.map (id : V F → V F) (plane (F := F))
    have inj : Function.Injective T := Prod.map_injective.mpr ⟨Function.injective_id,plane_inj⟩
    rw [← Set.ncard_image_of_injective _ inj]
    unfold Iplane
    rw [hs]
    congr 1
    ext p
    constructor
    · rintro ⟨hp,⟨q,hq,r⟩,hi⟩
      exact ⟨(p.1,q),⟨hp,hq,r.symm ▸ hi⟩, Prod.ext rfl r⟩
    · rintro ⟨⟨p,q⟩,⟨hp,hq,hi⟩,rfl⟩
      exact ⟨hp,⟨q,hq,rfl⟩,hi⟩
  · ext p
    simp only [Eset,ec,Rset,Set.mem_setOf_eq,and_assoc]

private def good (A : Set F) (L : Set (F × F)) : Prop :=
    (Rset F A L).ncard = A.ncard * L.ncard ∧
    (Sset F A L).ncard = A.ncard * L.ncard ∧
    (Eset F A L).ncard = Iplane F A L
private theorem transport (f : F →+* G) (A : Set F) (L : Set (F × F)) :
    good (f '' A) (Prod.map f f '' L) ↔ good A L := by
  let B := f '' A
  let D := Prod.map f f '' L
  let T := Prod.map f (Prod.map f f)
  have inj2 : Function.Injective (Prod.map f f) :=
    Prod.map_injective.mpr ⟨f.injective,f.injective⟩
  have inj : Function.Injective T := Prod.map_injective.mpr ⟨f.injective,inj2⟩
  have injP : Function.Injective (Prod.map T T) := Prod.map_injective.mpr ⟨inj,inj⟩
  have r : Rset G B D = T '' Rset F A L := by
    ext p
    constructor
    · rintro ⟨⟨x,hx,e⟩,⟨y,hy,r⟩⟩
      exact ⟨(x,y),⟨hx,hy⟩,Prod.ext e r⟩
    · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩⟩
  have p : pc (Rset G B D) = Prod.map T T '' pc (Rset F A L) := by
    rw [r]
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩,h⟩
      refine ⟨(s,t),⟨hs,ht,?_⟩,rfl⟩
      simp only [plane,planeSet,T,Prod.map_apply,Set.mem_setOf_eq] at h ⊢
      apply f.injective
      simpa only [map_add,map_mul] using! h
    · rintro ⟨⟨s,t⟩,⟨hs,ht,h⟩,hxy⟩
      rw [←hxy]
      refine ⟨⟨_,hs,rfl⟩,⟨_,ht,rfl⟩,?_⟩
      simp only [plane,planeSet,T,Prod.map_apply,Set.mem_setOf_eq] at h ⊢
      simpa only [map_add,map_mul] using! congrArg f h
  have e : ec (Rset G B D) = Prod.map T T '' ec (Rset F A L) := by
    rw [r]
    ext ⟨x,y⟩
    constructor
    · rintro ⟨⟨s,hs,rfl⟩,⟨t,ht,rfl⟩,h⟩
      refine ⟨(s,t),⟨hs,ht,?_⟩,rfl⟩
      apply f.injective
      simpa only [map_add,map_mul] using! h
    · rintro ⟨⟨s,t⟩,⟨hs,ht,h⟩,hxy⟩
      rw [←hxy]
      refine ⟨⟨_,hs,rfl⟩,⟨_,ht,rfl⟩,?_⟩
      simpa only [map_add,map_mul] using! congrArg f h
  obtain ⟨u,v,w⟩ := counts A L
  obtain ⟨u',v',w'⟩ := counts B D
  unfold good
  rw [u,v,w,u',v',w',e,p,r]
  simp only [Set.ncard_image_of_injective _ f.injective,Set.ncard_image_of_injective _ inj2,
    Set.ncard_image_of_injective _ inj,Set.ncard_image_of_injective _ injP]

private theorem smallSets (F : Type) [Field F] (A : Finset F) (L : Finset (F × F)) :
    (let R : Set (F × (F × F)) := {p | p.1 ∈ A ∧ p.2 ∈ L}
     let S : Set (Set (F × (F × F))) :=
       {pl | ∃ x' ∈ A, ∃ st ∈ L,
         pl = {q : F × (F × F) | q.1 * st.1 + st.2 = x' * q.2.1 + q.2.2}}
     let E : Set ((F × (F × F)) × (F × (F × F))) :=
       {p | p.1.1 ∈ A ∧ p.1.2 ∈ L ∧ p.2.1 ∈ A ∧ p.2.2 ∈ L ∧
            p.1.1 * p.1.2.1 + p.1.2.2 = p.2.1 * p.2.2.1 + p.2.2.2}
     R.ncard = A.card * L.card ∧ S.ncard = A.card * L.card ∧ E.ncard =
      Set.ncard {rp : (F × (F × F)) × Set (F × (F × F)) |
        rp.1 ∈ R ∧ rp.2 ∈ S ∧ rp.1 ∈ rp.2}) ↔ good (A : Set F) L := by
  have hs : Sset F A L = {pl | ∃ x' ∈ A, ∃ st ∈ L, pl =
      {q : F × (F × F) | q.1 * st.1 + st.2 = x' * q.2.1 + q.2.2}} := by
    unfold Sset planeSet
    simp only [Finset.mem_coe]
    congr 1
    funext pl
    apply propext
    refine exists_congr fun x => and_congr_right fun _ =>
      exists_congr fun st => and_congr_right fun _ => ?_
    apply iff_of_eq
    congr 1
    ext p
    exact eq_comm
  unfold good Iplane
  rw [hs, Set.ncard_coe_finset, Set.ncard_coe_finset]
  rfl

private theorem pull (f : G →+* F) (A : Set F) (L : Set (F × F))
    (hA : A ⊆ Set.range f) (hL : L ⊆ Set.range (Prod.map f f))
    (af : A.Finite) (lf : L.Finite)
    (h : ∀ (X : Set G) (Y : Set (G × G)), X.Finite → Y.Finite → good X Y) : good A L := by
  have hij : Function.Injective (Prod.map f f) :=
    Prod.map_injective.mpr ⟨f.injective,f.injective⟩
  have q := (transport f _ _).mpr (h (f ⁻¹' A) (Prod.map f f ⁻¹' L)
    (af.preimage f.injective.injOn) (lf.preimage hij.injOn))
  rwa [Set.image_preimage_eq_of_subset hA,Set.image_preimage_eq_of_subset hL] at q

private theorem small (h : Audit.A3254.claim_16) (F : Type) [Field F]
    (A : Set F) (L : Set (F × F)) (af : A.Finite) (lf : L.Finite) : good A L := by
  have q := (smallSets F af.toFinset lf.toFinset).mp (h F _ _)
  rwa [af.coe_toFinset,lf.coe_toFinset] at q

private theorem forward (h : Audit.A3254.claim_16) : Audit.A3254s16.claim_1.{u} := by
  intro F _ A L af lf
  let U := A ∪ (Prod.fst '' L ∪ Prod.snd '' L)
  have uf : U.Finite := af.union ((lf.image Prod.fst).union (lf.image Prod.snd))
  let K := Subfield.closure U
  haveI : Countable U := uf.countable.to_subtype
  haveI : Countable K := Cardinal.mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max U).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have au : A ⊆ Set.range K.subtype := fun x hx =>
    ⟨⟨x,Subfield.subset_closure (Or.inl hx)⟩,rfl⟩
  have lu : L ⊆ Set.range (Prod.map K.subtype K.subtype) := by
    rintro ⟨a,b⟩ hab
    have ha : a ∈ K := Subfield.subset_closure (Or.inr (Or.inl ⟨(a,b),hab,rfl⟩))
    have hb : b ∈ K := Subfield.subset_closure (Or.inr (Or.inr ⟨(a,b),hab,rfl⟩))
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),rfl⟩
  apply pull K.subtype _ _ au lu af lf
  intro X Y xf yf
  let e := (equivShrink.{0} K).symm
  letI := e.field
  let g : Shrink.{0} K →+* K := e.ringEquiv.toRingHom
  apply pull g X Y _ _ xf yf (small h _)
  · intro x _
    exact ⟨e.symm x, e.apply_symm_apply x⟩
  · rintro ⟨x,y⟩ _
    exact ⟨(e.symm x,e.symm y), Prod.ext (e.apply_symm_apply x) (e.apply_symm_apply y)⟩

private theorem backward (h : Audit.A3254s16.claim_1.{u}) : Audit.A3254.claim_16 := by
  intro F _ A L
  let f : F →+* ULift.{u} F := ULift.ringEquiv.symm.toRingHom
  apply (smallSets F A L).mpr
  apply (transport f _ _).mp
  exact h _ _ _ (A.finite_toSet.image _) (L.finite_toSet.image _)

theorem solution : Audit.A3254.claim_16 ↔ Audit.A3254s16.claim_1 := ⟨forward,backward⟩

end Sub.S3254s16
