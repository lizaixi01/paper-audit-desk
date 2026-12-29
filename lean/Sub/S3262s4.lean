import Mathlib
import Audit.A3262
import Audit.A3262s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3262s4

open Audit.A3262
open Audit.A3262s4 hiding Compatible IsSlice cutOfSlice

private def rawQ (Q : Qvr) : QuiverData := ⟨Q.V,Q.A,Q.s,Q.e⟩
variable (Q : Qvr) (C D : Set Q.A)

private def mkWalk (y : Q.V) : List (Q.A × Bool) → UWalk Q
  | [] => .nil y
  | (a,b) :: p => .step a b (mkWalk y p)

private def steps : UWalk Q → List (Q.A × Bool)
  | .nil _ => []
  | .step a b w => (a,b) :: steps w

private theorem path (x y : Q.V) (p : List (Q.A × Bool)) (h : IsWalk (rawQ Q) x y p) :
    wValid (mkWalk Q y p) ∧ wStart (mkWalk Q y p) = x ∧ wEnd (mkWalk Q y p) = y := by
  induction p generalizing x with
  | nil => exact ⟨trivial,Eq.symm (show x = y from h),rfl⟩
  | cons z p ih =>
    obtain ⟨u,t,r⟩ := ih (stepEnd (rawQ Q) z) h.2
    rcases z with ⟨a,b⟩
    exact ⟨⟨u,t.symm⟩,h.1,r⟩

private theorem route (w : UWalk Q) (h : wValid w) :
    IsWalk (rawQ Q) (wStart w) (wEnd w) (steps Q w) := by
  induction w with
  | nil x => exact rfl
  | step a d w ih =>
    have t : stepEnd (rawQ Q) (a,d) = wStart w := h.2
    exact ⟨rfl, t.symm ▸ ih h.1⟩

private theorem g1 (y : Q.V) (p : List (Q.A × Bool)) :
    wGrade (fun a => a ∈ C) (mkWalk Q y p) = walkGrade (rawQ Q) C p := by
  induction p with
  | nil => rfl
  | cons z p ih =>
    rcases z with ⟨a,b⟩
    rw [mkWalk,wGrade,ih]
    rfl

private theorem g2 (w : UWalk Q) :
    wGrade (fun a => a ∈ C) w = walkGrade (rawQ Q) C (steps Q w) := by
  induction w with
  | nil x => rfl
  | step a d w ih =>
    rw [wGrade,ih]
    rfl

private theorem con : Connected (rawQ Q) ↔
    ∀ x y : Q.V, ∃ w : UWalk Q, wValid w ∧ wStart w = x ∧ wEnd w = y := by
  constructor
  · intro h x y
    obtain ⟨p,hp⟩ := h x y
    exact ⟨_,path Q x y p hp⟩
  · intro h x y
    obtain ⟨w,u,v,t⟩ := h x y
    exact ⟨_,v ▸ t ▸ route Q w u⟩

private theorem compatible : Compatible (rawQ Q) D C ↔ Audit.A3262s4.Compatible Q (fun a => a ∈ C) (fun a => a ∈ D) := by
  constructor
  · intro h w v t
    have p := route Q w v
    rw [← t] at p
    rw [g2,g2]
    exact (h _ _ p).symm
  · intro h x p hp
    obtain ⟨v,u,t⟩ := path Q x x p hp
    exact ((g1 Q D x p).symm.trans (h _ v (u.trans t.symm)).symm).trans (g1 Q C x p)

private def predOf {A : Type} (S : Set A) : A → Prop := fun x => x ∈ S

private theorem sliced (S : Set (Q.V × ℤ)) :
    IsSlice (rawQ Q) C S ↔ Audit.A3262s4.IsSlice Q (predOf C) (predOf S) := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨p,fun a l => q (a,l)⟩
  · rintro ⟨p,q⟩
    exact ⟨p,fun e => q e.1 e.2⟩

private def slicer :
    {S : Set (Q.V × ℤ) // IsSlice (rawQ Q) C S} ≃ SliceOf Q (predOf C) where
  toFun S := ⟨predOf S.1,(sliced Q C S.1).mp S.2⟩
  invFun S := ⟨{x | S.1 x},(sliced Q C _).mpr S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def sets :
    {D : Set Q.A // Compatible (rawQ Q) D C} ≃
      {D : Q.A → Prop // Audit.A3262s4.Compatible Q (predOf C) D} where
  toFun D := ⟨predOf D.1,(compatible Q C D.1).mp D.2⟩
  invFun D := ⟨{a | D.1 a},(compatible Q C _).mpr D.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def quotEquiv : Quot (SliceRel (rawQ Q) C) ≃ sliceQuot Q (predOf C) := by
  apply Quot.congr (slicer Q C)
  intro S T
  change (∃ k, T.1 = shiftSlice (Q:=rawQ Q) k S.1) ↔ sliceRel Q (predOf C) (slicer Q C S) (slicer Q C T)
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,fun x l => ?_⟩
    exact Set.ext_iff.mp h (x,l)
  · rintro ⟨k,h⟩
    exact ⟨k,Set.ext fun p => h p.1 p.2⟩

private theorem bij :
  (∃ f : Quot (SliceRel (rawQ Q) C) → {D : Set Q.A // Compatible (rawQ Q) D C},
    (∀ S : {S : Set (Q.V × ℤ) // IsSlice (rawQ Q) C S},
      (f (Quot.mk (SliceRel (rawQ Q) C) S)).1 = cutOfSlice (rawQ Q) C S.1) ∧
    Function.Bijective f) ↔
  (∃ f : sliceQuot Q (predOf C) → {D : Q.A → Prop // Audit.A3262s4.Compatible Q (predOf C) D},
    Function.Bijective f ∧
    (∀ (S : SliceOf Q (predOf C)) (a : Q.A),
      (f (@Quotient.mk _ (sliceSetoid Q (predOf C)) S)).1 a ↔ Audit.A3262s4.cutOfSlice Q (predOf C) S a)) := by
  constructor
  · rintro ⟨f,h,b⟩
    refine ⟨sets Q C ∘ f ∘ (quotEquiv Q C).symm,
      (sets Q C).bijective.comp (b.comp (quotEquiv Q C).symm.bijective),?_⟩
    intro S a
    exact Set.ext_iff.mp (h ((slicer Q C).symm S)) a
  · rintro ⟨f,b,h⟩
    refine ⟨(sets Q C).symm ∘ f ∘ quotEquiv Q C,?_,
      (sets Q C).symm.bijective.comp (b.comp (quotEquiv Q C).bijective)⟩
    intro S
    exact Set.ext fun a => h (slicer Q C S) a

theorem solution : Audit.A3262.claim_4 ↔ Audit.A3262s4.claim_1 := by
  constructor
  · intro h T P conn
    let D : Set T.A := {a | P a}
    obtain ⟨f,g⟩ := h (rawQ T) D ((con T).mpr conn)
    obtain ⟨j,u,t⟩ := (bij T D).mp f
    refine ⟨j,u,t,?_⟩
    intro S
    obtain ⟨i,p,q⟩ := g _ ((slicer T D).symm S).2
    have bv : Function.Bijective i.onV :=
      ⟨i.left_invV.injective,i.right_invV.surjective⟩
    have ba : Function.Bijective i.onA :=
      ⟨i.left_invA.injective,i.right_invA.surjective⟩
    exact ⟨i.onV,i.onA,bv,ba,p,q,fun a => (i.map_s a).symm,fun a => (i.map_e a).symm⟩
  · intro h T D conn
    let P : Qvr := ⟨T.V,T.A,T.s,T.e⟩
    obtain ⟨j,u,t,g⟩ := h P (predOf D) ((con P).mp conn)
    refine ⟨(bij P D).mpr ⟨j,u,t⟩,?_⟩
    intro S s
    obtain ⟨vf,af,vb,ab,ve,ae,se,te⟩ := g (slicer P D ⟨S,s⟩)
    let v := Equiv.ofBijective vf vb
    let a := Equiv.ofBijective af ab
    exact ⟨{ onV := vf
             onA := af
             map_s := fun p => (se p).symm
             map_e := fun p => (te p).symm
             invV := v.symm
             invA := a.symm
             left_invV := v.symm_apply_apply
             right_invV := v.apply_symm_apply
             left_invA := a.symm_apply_apply
             right_invA := a.apply_symm_apply },ve,ae⟩

end Sub.S3262s4
