import Mathlib
import Audit.A3262
import Audit.A3262s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3262s7

open Audit.A3262 Audit.A3262s7

variable (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ)

private theorem append (x y z : Q.V) (a b : List (Q.A × Bool))
    (p : IsWalk Q x y a) (q : IsWalk Q y z b) : IsWalk Q x z (a ++ b) := by
  induction a generalizing x with
  | nil =>
    change x = y at p
    subst x
    exact q
  | cons e a ih => exact ⟨p.1,ih _ p.2⟩

private theorem connected : Connected Q ↔ ∀ u v, QuiverConnected Q.s Q.e u v := by
  constructor
  · intro h u v
    obtain ⟨w,hw⟩ := h u v
    induction w generalizing u with
    | nil =>
      change u = v at hw
      exact hw ▸ QuiverConnected.refl u
    | cons a w ih =>
      apply QuiverConnected.trans _ (ih (stepEnd Q a) hw.2)
      have k := hw.1
      rw [← k]
      rcases a with ⟨a, _|_⟩
      · exact QuiverConnected.bwd a rfl rfl
      · exact QuiverConnected.fwd a rfl rfl
  · intro h u v
    induction h u v with
    | refl x => exact ⟨[],rfl⟩
    | fwd a p q => exact ⟨[(a,true)],p,q⟩
    | bwd a p q => exact ⟨[(a,false)],q,p⟩
    | trans a b i j =>
      obtain ⟨w,hw⟩ := i
      obtain ⟨l,hl⟩ := j
      exact ⟨_,append Q _ _ _ w l hw hl⟩

private theorem edge (a : Q.A × ℤ) (u v : Q.V × ℤ) :
    zEdge Q.s Q.e C a u v ↔ u = (coverQuiver Q C).s a ∧ v = (coverQuiver Q C).e a := by
  classical
  change _ ↔ u = (Q.s a.1,a.2) ∧ v = (Q.e a.1,a.2-arrowGrade Q C a.1)
  by_cases h : a.1 ∈ C <;> simp [zEdge,arrowGrade,h]

private theorem inside (a : Q.A × ℤ) :
    a ∈ sliceArrows Q.s Q.e C S ↔ (coverQuiver Q C).s a ∈ S ∧ (coverQuiver Q C).e a ∈ S := by
  constructor
  · rintro ⟨u,hu,v,hv,h⟩
    obtain ⟨rfl,rfl⟩ := (edge Q C a u v).mp h
    exact ⟨hu,hv⟩
  · rintro ⟨p,q⟩
    exact ⟨_,p,_,q,(edge Q C a _ _).mpr ⟨rfl,rfl⟩⟩

private theorem slicing : IsSlice Q C S ↔ isSlice Q.s Q.e C S := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,?_⟩
    intro a u v e
    obtain ⟨rfl,rfl⟩ := (edge Q C a u v).mp e
    exact g a
  · rintro ⟨h,g⟩
    exact ⟨h, fun a => g a _ _ ((edge Q C a _ _).mpr ⟨rfl,rfl⟩)⟩

private theorem cuts : Audit.A3262.cutOfSlice Q C S = Audit.A3262s7.cutOfSlice Q.s Q.e C S := by
  ext a
  exact not_congr (exists_congr fun l => (inside Q C S (a,l)).symm)

private theorem src : IsSliceStrictSource Q C S x ↔ isStrictSourceS Q.s Q.e C S x := by
  constructor
  · rintro ⟨hx,f,g⟩
    refine ⟨hx,?_,?_⟩
    · intro a u z h
      exact f a ((edge Q C a u x).mp z).2.symm ((inside Q C S a).mp h).1
    · intro a v z
      have h := ((edge Q C a x v).mp z).1.symm
      exact (inside Q C S a).mpr ⟨h.symm ▸ hx,g a h⟩
  · rintro ⟨hx,f,g⟩
    refine ⟨hx,?_,?_⟩
    · intro a h u
      exact f a _ ((edge Q C a _ x).mpr ⟨rfl,h.symm⟩)
        ((inside Q C S a).mpr ⟨u,h.symm ▸ hx⟩)
    · intro a h
      exact ((inside Q C S a).mp (g a _ ((edge Q C a x _).mpr ⟨h.symm,rfl⟩))).2

private theorem sink : IsSliceStrictSink Q C S x ↔ isStrictSinkS Q.s Q.e C S x := by
  constructor
  · rintro ⟨hx,f,g⟩
    refine ⟨hx,?_,?_⟩
    · intro a v z h
      exact f a ((edge Q C a x v).mp z).1.symm ((inside Q C S a).mp h).2
    · intro a u z
      have h := ((edge Q C a u x).mp z).2.symm
      exact (inside Q C S a).mpr ⟨g a h,h.symm ▸ hx⟩
  · rintro ⟨hx,f,g⟩
    refine ⟨hx,?_,?_⟩
    · intro a h u
      exact f a _ ((edge Q C a x _).mpr ⟨h.symm,rfl⟩)
        ((inside Q C S a).mpr ⟨h.symm ▸ hx,u⟩)
    · intro a h
      exact ((inside Q C S a).mp (g a _ ((edge Q C a _ x).mpr ⟨rfl,h.symm⟩))).1

private theorem plus : sliceMutPlus (Q:=Q) x S = muPlusS S x := by
  simp only [sliceMutPlus,muPlusS,tauPowV,sub_eq_add_neg]

theorem solution : Audit.A3262.claim_7 ↔ Audit.A3262s7.claim_1 := by
  unfold Audit.A3262.claim_7
  simp only [connected,slicing,src,sink,cuts,plus]
  constructor
  · intro h V A s t D hn U ht z hz
    exact h ⟨V,A,s,t⟩ D hn U z ht hz
  · intro h P D hn U z ht hz
    exact h P.V P.A P.s P.e D hn U ht z hz

end Sub.S3262s7
