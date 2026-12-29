import Mathlib
import Audit.A3262
import Audit.A3262s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3262s2

open Audit.A3262 Audit.A3262s2

private def forgetQ (Q : Quiv) : QuiverData := ⟨Q.V, Q.A, Q.s, Q.e⟩

private def asSet (T : TrQuiv) : Set T.A := {a | T.C a = true}

private theorem grade (T : TrQuiv) (a : T.A) :
    arrowGrade (forgetQ T.toQ) (asSet T) a = gC T a := by
  classical
  change (if a ∈ asSet T then (1:ℤ) else 0) = _
  unfold gC
  by_cases e : T.C a = true <;> simp [asSet,e]

private theorem total (T : TrQuiv) (p : List (T.A × Bool)) :
    walkGrade (forgetQ T.toQ) (asSet T) p = gWalk T p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change (if x.2 then arrowGrade (forgetQ T.toQ) (asSet T) x.1 else
        -arrowGrade (forgetQ T.toQ) (asSet T) x.1) +
      walkGrade (forgetQ T.toQ) (asSet T) p = (if x.2 then gC T x.1 else -gC T x.1) + gWalk T p
    rw [grade,ih]

private theorem walk (Q : Quiv) (x y : Q.V) (p : List (Q.A × Bool)) :
    IsWalk (forgetQ Q) x y p ↔ IsWalkFrom Q x p ∧ endWalk Q x p = y := by
  induction p generalizing x with
  | nil => exact ⟨fun h => ⟨trivial,h⟩, fun h => h.2⟩
  | cons z p ih =>
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨s,t⟩ := (ih (Audit.A3262s2.stepEnd Q z)).mp h2
      exact ⟨⟨h1,s⟩,t⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,(ih (Audit.A3262s2.stepEnd Q z)).mpr ⟨h2,h3⟩⟩

private theorem upWalk (T : TrQuiv) (x y : T.V × ℤ) (p : List ((T.A × ℤ) × Bool)) :
    IsWalk (coverQuiver (forgetQ T.toQ) (asSet T)) x y p ↔
      IsWalkFrom (ZQ T) x p ∧ endWalk (ZQ T) x p = y := by
  induction p generalizing x with
  | nil => exact ⟨fun h => ⟨trivial,h⟩, fun h => h.2⟩
  | cons z p ih =>
    let D := coverQuiver (forgetQ T.toQ) (asSet T)
    have b : Audit.A3262.stepStart D z = Audit.A3262s2.stepStart (ZQ T) z := by
      unfold Audit.A3262.stepStart Audit.A3262s2.stepStart
      change (if z.2 then (T.s z.1.1,z.1.2) else (T.e z.1.1,z.1.2 -
        arrowGrade (forgetQ T.toQ) (asSet T) z.1.1)) = _
      rw [grade]
      rfl
    have d : Audit.A3262.stepEnd D z = Audit.A3262s2.stepEnd (ZQ T) z := by
      change (if z.2 then (T.e z.1.1,z.1.2 - arrowGrade (forgetQ T.toQ) (asSet T) z.1.1)
        else (T.s z.1.1,z.1.2)) = _
      rw [grade]
      rfl
    change (Audit.A3262.stepStart D z = x ∧ IsWalk D (Audit.A3262.stepEnd D z) y p) ↔ _
    rw [b,d]
    constructor
    · rintro ⟨h1,h2⟩
      obtain ⟨s,t⟩ := (ih _).mp h2
      exact ⟨⟨h1,s⟩,t⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,(ih _).mpr ⟨h2,h3⟩⟩

private def first (Q : QuiverData) (C : Set Q.A) : Prop :=
  ∀ (x y : Q.V) (p : List (Q.A × Bool)), IsWalk Q x y p →
  ∀ z : (coverQuiver Q C).V, (piHom Q C).onV z = x →
    (∃! q : (coverQuiver Q C).V × List ((coverQuiver Q C).A × Bool),
          IsWalk (coverQuiver Q C) z q.1 q.2 ∧ mapWalkList (piHom Q C) q.2 = p) ∧
    (∀ (t : (coverQuiver Q C).V) (w : List ((coverQuiver Q C).A × Bool)),
      x = y → IsWalk (coverQuiver Q C) z t w → mapWalkList (piHom Q C) w = p →
      t = tauPowV (-walkGrade Q C p) z)

private theorem back (h : Audit.A3262s2.claim_1) (T : TrQuiv) :
    first (forgetQ T.toQ) (asSet T) := by
  intro x y p hp z hz
  obtain ⟨u,l⟩ := z
  change u = x at hz
  subst u
  obtain ⟨p1,p2⟩ := (walk T.toQ x y p).mp hp
  obtain ⟨⟨w,⟨hw,pw⟩,uniq⟩,loop⟩ := h T x p p1 l
  constructor
  · refine ⟨(endWalk (ZQ T) (x,l) w, w),⟨(upWalk T _ _ w).mpr ⟨hw,rfl⟩,pw⟩,?_⟩
    rintro ⟨t,q⟩ ⟨hq,hp'⟩
    obtain ⟨a,b⟩ := (upWalk T (x,l) t q).mp hq
    have u := uniq q ⟨a,hp'⟩
    subst q
    exact Prod.ext b.symm rfl
  · intro t q xy hq hpr
    obtain ⟨a,b⟩ := (upWalk T (x,l) t q).mp hq
    have u := loop (p2.trans xy.symm) q a hpr
    change t = (x,l + -walkGrade (forgetQ T.toQ) (asSet T) p)
    rw [sub_eq_add_neg] at u
    exact (b.symm.trans u).trans
      (congrArg (fun n : ℤ => ((x,l + -n) : T.V × ℤ)) (total T p).symm)

theorem solution : Audit.A3262.claim_2 ↔ Audit.A3262s2.claim_1 := by
  constructor
  · intro h T x p hp l
    let y := endWalk T.toQ x p
    have q := h (forgetQ T.toQ) (asSet T) x y p
      ((walk T.toQ x y p).mpr ⟨hp,rfl⟩) (x,l) rfl
    obtain ⟨⟨⟨t,w⟩,⟨hw,pw⟩,uniq⟩,loop⟩ := q
    constructor
    · refine ⟨w,⟨((upWalk T (x,l) t w).mp hw).1,pw⟩,?_⟩
      rintro z ⟨hz,pz⟩
      exact congrArg Prod.snd (uniq (endWalk (ZQ T) (x,l) z,z)
        ⟨(upWalk T (x,l) _ z).mpr ⟨hz,rfl⟩,pz⟩)
    · intro hy z hz pz
      have e := loop (endWalk (ZQ T) (x,l) z) z hy.symm
        ((upWalk T (x,l) _ z).mpr ⟨hz,rfl⟩) pz
      rw [sub_eq_add_neg]
      exact e.trans (congrArg (fun n : ℤ => ((x,l + -n) : T.V × ℤ)) (total T p))
  · intro h Q C
    classical
    let T : TrQuiv := ⟨Q.V,Q.A,Q.s,Q.e,fun a => decide (a ∈ C)⟩
    have e : (asSet T : Set Q.A) = C := by
      ext x
      change decide (x ∈ C) = true ↔ _
      exact decide_eq_true_iff
    change first Q C
    rw [← e]
    exact back h T

end Sub.S3262s2
