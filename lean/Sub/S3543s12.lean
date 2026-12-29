import Mathlib
import Audit.A3543
import Audit.A3543s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3543s12

open CategoryTheory Limits
open Audit.A3543
open Audit.A3543s12 (TTFTriple IsStrict IsShortExact TwoSidedIdeal' IsIdempotentIdeal)

private theorem transportTorsion {A : Type 1} [Category.{0} A] [Abelian A]
    (X Y : ObjectProperty A) : IsTorsionPair X Y ↔ Audit.A3543s12.IsTorsionPair X Y := by
  constructor
  · rintro ⟨hx,hy,hom,he⟩
    refine ⟨fun ⟨i⟩ => hx.of_iso i,fun ⟨i⟩ => hy.of_iso i,hom,?_⟩
    intro M
    obtain ⟨S,rfl,hS,h₁,h₂⟩ := he M
    refine ⟨_,_,S.f,S.g,h₁,h₂,hS.mono_f,hS.epi_g,S.zero,?_⟩
    intro W h hh
    obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift' hS.fIsKernel h hh
    exact ⟨l,hl⟩
  · rintro ⟨hx,hy,hom,he⟩
    refine ⟨⟨fun i => hx ⟨i⟩⟩,⟨fun i => hy ⟨i⟩⟩,hom,?_⟩
    intro M
    obtain ⟨x,y,f,g,hx',hy',hf,hg,h0,h⟩ := he M
    let S := ShortComplex.mk f g h0
    refine ⟨S,rfl,{exact := S.exact_of_f_is_kernel ?_,mono_f := hf,epi_g := hg},hx',hy'⟩
    exact KernelFork.IsLimit.ofι' f h0
      (fun k hk => ⟨(h k hk).choose,(h k hk).choose_spec⟩)

private def triples (A : Type 1) [Category.{0} A] [Abelian A] :
    TTFTripleType A ≃ TTFTriple A where
  toFun t := ⟨t.val.1,t.val.2.1,t.val.2.2,(transportTorsion _ _).mp t.property.1,
    (transportTorsion _ _).mp t.property.2⟩
  invFun t := ⟨(t.X,t.Y,t.Z),(transportTorsion _ _).mpr t.xy_torsion,
    (transportTorsion _ _).mpr t.yz_torsion⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def recordIdeal {R : Type} [Ring R] (I : TwoSidedIdeal R) : TwoSidedIdeal' R :=
  ⟨(I : Set R),I.zero_mem,I.add_mem,I.neg_mem,
    fun r {_} h => I.mul_mem_left r _ h,fun {_} r h => I.mul_mem_right _ r h⟩

private def unpackIdeal {R : Type} [Ring R] (I : TwoSidedIdeal' R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' I.carrier I.zero_mem' I.add_mem' I.neg_mem'
    (fun {_ _} h => I.mul_mem_left' _ h) (fun {_ _} h => I.mul_mem_right' _ h)

private theorem mulClosure {R : Type} [Ring R] (I : TwoSidedIdeal R) (x : R) :
    x ∈ twoSidedIdealMul I I ↔
    x ∈ AddSubgroup.closure {z : R | ∃ a ∈ I, ∃ b ∈ I, z = a * b} := by
  let U := AddSubgroup.closure {z : R | ∃ a ∈ I, ∃ b ∈ I, z = a * b}
  constructor
  · intro h
    have aux : ∀ r t : R, r*x*t ∈ U := by
      refine TwoSidedIdeal.span_induction (p := fun z _ => ∀ r t : R, r*z*t ∈ U)
        ?_ ?_ ?_ ?_ ?_ ?_ h
      · rintro _ ⟨a,ha,b,hb,rfl⟩ r t
        apply AddSubgroup.subset_closure
        exact ⟨r*a,I.mul_mem_left _ _ ha,b*t,I.mul_mem_right _ _ hb,by simp only [mul_assoc]⟩
      · intro r t
        simp [U]
      · intro a b _ _ ha hb r t
        simpa only [mul_add, add_mul] using U.add_mem (ha r t) (hb r t)
      · intro a _ ha r t
        simpa only [mul_neg, neg_mul] using U.neg_mem (ha r t)
      · intro u a _ ha r t
        simpa only [mul_assoc] using ha (r*u) t
      · intro u a _ ha r t
        simpa only [mul_assoc] using ha r (u*t)
    simpa only [one_mul,mul_one] using aux 1 1
  · intro h
    let J := twoSidedIdealMul I I
    refine AddSubgroup.closure_induction (p := fun z _ => z ∈ J)
      (fun a ha => TwoSidedIdeal.subset_span ha) J.zero_mem
      (fun _ _ _ _ u v => J.add_mem u v) (fun _ _ u => J.neg_mem u) h

private theorem translateIdeal {R : Type} [Ring R] (I : TwoSidedIdeal R) :
    twoSidedIdealMul I I = I ↔ IsIdempotentIdeal (recordIdeal I) := by
  constructor
  · intro e x hx
    apply (mulClosure I x).mp
    rw [e]
    exact hx
  · intro h
    apply le_antisymm
    · apply TwoSidedIdeal.span_le.mpr
      rintro _ ⟨a,ha,b,hb,rfl⟩
      exact I.mul_mem_left _ _ hb
    · exact fun x hx => (mulClosure I x).mpr (h x hx)

private theorem roundRecord {R : Type} [Ring R] (x : TwoSidedIdeal' R) :
    recordIdeal (unpackIdeal x) = x := by
  have e : (recordIdeal (unpackIdeal x)).carrier = x.carrier := by
    ext y
    exact TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  generalize recordIdeal (unpackIdeal x) = v at e ⊢
  cases v
  cases x
  simp only at e
  subst_vars
  rfl

private def ideals (R : Type) [Ring R] :
    IdempotentIdeal R ≃ Audit.A3543s12.IdempotentIdeal R where
  toFun x := ⟨recordIdeal x.val,(translateIdeal _).mp x.property⟩
  invFun y := ⟨unpackIdeal y.ideal,(translateIdeal _).mpr (by rw [roundRecord]; exact y.idempotent)⟩
  left_inv x := by
    apply Subtype.ext
    apply TwoSidedIdeal.ext
    intro z
    change z ∈ unpackIdeal (recordIdeal x.val) ↔ z ∈ x.val
    unfold unpackIdeal
    rw [TwoSidedIdeal.mem_mk']
    rfl
  right_inv y := by
    cases y
    simp [roundRecord]

private noncomputable def recordRec {A : Type 1} [Category.{0} A] [Abelian A]
    (x : RecollementOf A) : Audit.A3543s12.Recollement A := by
  letI : Category.{0} x.B := x.catB
  letI : Category.{0} x.C := x.catC
  letI : Abelian x.B := x.abB
  letI : Abelian x.C := x.abC
  let d := x.data
  exact {
    B := x.B
    C := x.C
    i_upper_star := d.iStar
    i_star := d.iLowerStar
    i_shriek_upper := d.iShriek
    j_shriek_lower := d.jShriek
    j_upper_star := d.jStar
    j_star := d.jLowerStar
    i_upper_star_add := fun _ _ => d.iStar_additive.map_add
    i_star_add := fun _ _ => d.iLowerStar_additive.map_add
    i_shriek_upper_add := fun _ _ => d.iShriek_additive.map_add
    j_shriek_lower_add := fun _ _ => d.jShriek_additive.map_add
    j_upper_star_add := fun _ _ => d.jStar_additive.map_add
    j_star_add := fun _ _ => d.jLowerStar_additive.map_add
    adj_j_shriek_lower := ⟨d.adjJLeft⟩
    adj_j_star := ⟨d.adjJRight⟩
    adj_i_upper_star := ⟨d.adjILeft⟩
    adj_i_shriek_upper := ⟨d.adjIRight⟩
    i_star_ff := fun _ _ => ⟨d.iLowerStar_faithful.map_injective,d.iLowerStar_full.map_surjective⟩
    j_shriek_lower_ff := fun _ _ => ⟨d.jShriek_faithful.map_injective,d.jShriek_full.map_surjective⟩
    j_star_ff := fun _ _ => ⟨d.jLowerStar_faithful.map_injective,d.jLowerStar_full.map_surjective⟩
    image_eq_ker := fun X => by
      change d.iLowerStar.essImage X ↔ _
      rw [d.essImage_eq_kernel]
      exact IsZero.iff_id_eq_zero _
  }

private noncomputable def unpackRec {A : Type 1} [Category.{0} A] [Abelian A]
    (y : Audit.A3543s12.Recollement A) : RecollementOf A := by
  letI : Category.{0} y.B := y.catB
  letI : Category.{0} y.C := y.catC
  letI : Abelian y.B := y.abelianB
  letI : Abelian y.C := y.abelianC
  exact ⟨y.B,y.catB,y.abelianB,y.C,y.catC,y.abelianC,{
    iStar := y.i_upper_star
    iLowerStar := y.i_star
    iShriek := y.i_shriek_upper
    jShriek := y.j_shriek_lower
    jStar := y.j_upper_star
    jLowerStar := y.j_star
    iStar_additive := ⟨fun {_ _ _ _} => y.i_upper_star_add _ _⟩
    iLowerStar_additive := ⟨fun {_ _ _ _} => y.i_star_add _ _⟩
    iShriek_additive := ⟨fun {_ _ _ _} => y.i_shriek_upper_add _ _⟩
    jShriek_additive := ⟨fun {_ _ _ _} => y.j_shriek_lower_add _ _⟩
    jStar_additive := ⟨fun {_ _ _ _} => y.j_upper_star_add _ _⟩
    jLowerStar_additive := ⟨fun {_ _ _ _} => y.j_star_add _ _⟩
    adjJLeft := y.adj_j_shriek_lower.some
    adjJRight := y.adj_j_star.some
    adjILeft := y.adj_i_upper_star.some
    adjIRight := y.adj_i_shriek_upper.some
    iLowerStar_full := ⟨fun {X Y} => (y.i_star_ff X Y).2⟩
    iLowerStar_faithful := ⟨fun {X Y} => (y.i_star_ff X Y).1⟩
    jShriek_full := ⟨fun {X Y} => (y.j_shriek_lower_ff X Y).2⟩
    jShriek_faithful := ⟨fun {X Y} => (y.j_shriek_lower_ff X Y).1⟩
    jLowerStar_full := ⟨fun {X Y} => (y.j_star_ff X Y).2⟩
    jLowerStar_faithful := ⟨fun {X Y} => (y.j_star_ff X Y).1⟩
    essImage_eq_kernel := by
      funext X
      exact propext ((y.image_eq_ker X).trans (IsZero.iff_id_eq_zero _).symm)
  }⟩

private noncomputable def recClasses (A : Type 1) [Category.{0} A] [Abelian A] :
    RecollementClasses A ≃ Quot (Audit.A3543s12.RecollementEquiv A) := by
  let E := recollementSetoid A
  let F := Audit.A3543s12.RecollementEquiv A
  let f : Quot E.r → Quot F := Quot.map recordRec (fun {_ _} e => e)
  let g : Quot F → Quot E.r := Quot.map unpackRec (fun {_ _} e => e)
  refine ⟨f,g,?_,?_⟩
  · intro x
    refine Quot.inductionOn x (fun t => ?_)
    change Quot.mk E.r (unpackRec (recordRec t)) = Quot.mk E.r t
    exact Quot.sound (show E.r (unpackRec (recordRec t)) t from E.refl t)
  · intro y
    refine Quot.inductionOn y (fun u => ?_)
    change Quot.mk F (recordRec (unpackRec u)) = Quot.mk F u
    exact Quot.sound (show F (recordRec (unpackRec u)) u from E.refl (unpackRec u))

theorem solution : Audit.A3543.claim_12 ↔ Audit.A3543s12.claim_1 := by
  unfold Audit.A3543.claim_12 Audit.A3543s12.claim_1
  refine forall_congr' fun R => forall_congr' fun _ => ?_
  let left := recClasses (ModuleCat.{0} Rᵐᵒᵖ)
  let mid := triples (ModuleCat.{0} Rᵐᵒᵖ)
  let right := ideals R
  constructor
  · rintro ⟨⟨a⟩,⟨b⟩⟩
    exact ⟨⟨(left.symm.trans a).trans mid⟩,⟨(mid.symm.trans b).trans right⟩⟩
  · rintro ⟨⟨a⟩,⟨b⟩⟩
    exact ⟨⟨(left.trans a).trans mid.symm⟩,⟨(mid.trans b).trans right.symm⟩⟩

end Sub.S3543s12
