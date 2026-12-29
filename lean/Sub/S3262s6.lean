import Mathlib
import Audit.A3262
import Audit.A3262s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3262s6

open Audit.A3262 Audit.A3262s6

variable {V : Type}

private def sliceG (E : V × ℤ → V × ℤ → Prop) (S : Set (V × ℤ)) : Prop :=
  (∀ u, ∃! l, (u,l) ∈ S) ∧ ∀ u v, E u v → u ∈ S → v ∈ S ∨ (v.1,v.2+1) ∈ S

private def srcG (E : V × ℤ → V × ℤ → Prop) (S : Set (V × ℤ)) (x : V × ℤ) : Prop :=
  x ∈ S ∧ (∀ u, E u x → u ∉ S) ∧ ∀ v, E x v → v ∈ S

private def snkG (E : V × ℤ → V × ℤ → Prop) (S : Set (V × ℤ)) (x : V × ℤ) : Prop :=
  x ∈ S ∧ (∀ v, E x v → v ∉ S) ∧ ∀ u, E u x → u ∈ S

private def plusG (S : Set (V × ℤ)) (x : V × ℤ) := (S \ {x}) ∪ {(x.1,x.2-1)}
private def minusG (S : Set (V × ℤ)) (x : V × ℤ) := (S \ {x}) ∪ {(x.1,x.2+1)}

private def ruleG (E : V × ℤ → V × ℤ → Prop) : Prop :=
  ∀ S x, sliceG E S →
    (srcG E S x → sliceG E (plusG S x) ∧ snkG E (plusG S x) (x.1,x.2-1) ∧
      minusG (plusG S x) (x.1,x.2-1) = S) ∧
    (snkG E S x → sliceG E (minusG S x) ∧ srcG E (minusG S x) (x.1,x.2+1) ∧
      plusG (minusG S x) (x.1,x.2+1) = S)

private def rel (Q : QuiverData) (C : Set Q.A) (u v : Q.V × ℤ) : Prop :=
  ∃ a, (coverQuiver Q C).s a = u ∧ (coverQuiver Q C).e a = v

private theorem first : Audit.A3262.claim_6 ↔ ∀ (Q : QuiverData) (C : Set Q.A), ruleG (rel Q C) := by
  have sl (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) :
      Audit.A3262.IsSlice Q C S ↔ sliceG (rel Q C) S := by
    apply and_congr_right
    intro _
    constructor
    · rintro f u v ⟨a,rfl,rfl⟩
      exact f a
    · exact fun f a => f _ _ ⟨a,rfl,rfl⟩
  have so (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) :
      IsSliceStrictSource Q C S x ↔ srcG (rel Q C) S x := by
    constructor
    · rintro ⟨h,f,g⟩
      refine ⟨h,?_,?_⟩
      · rintro _ ⟨a,rfl,e⟩
        exact f a e
      · rintro _ ⟨a,e,rfl⟩
        exact g a e
    · rintro ⟨h,f,g⟩
      exact ⟨h,fun a e => f _ ⟨a,rfl,e⟩,fun a e => g _ ⟨a,e,rfl⟩⟩
  have si (Q : QuiverData) (C : Set Q.A) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) :
      IsSliceStrictSink Q C S x ↔ snkG (rel Q C) S x := by
    constructor
    · rintro ⟨h,f,g⟩
      refine ⟨h,?_,?_⟩
      · rintro _ ⟨a,e,rfl⟩
        exact f a e
      · rintro _ ⟨a,rfl,e⟩
        exact g a e
    · rintro ⟨h,f,g⟩
      exact ⟨h,fun a e => f _ ⟨a,e,rfl⟩,fun a e => g _ ⟨a,rfl,e⟩⟩
  simp only [Audit.A3262.claim_6, sl, so, si, ruleG, plusG, minusG, sliceMutPlus, sliceMutMinus,
    tauPowV, sub_eq_add_neg]

private def arrRel (Q : MyQ) (C : Set (Arr Q)) (u v : Q.V × ℤ) := Nonempty (ZE Q C u v)

private theorem second : Audit.A3262s6.claim_1 ↔ ∀ (Q : MyQ) (C : Set (Arr Q)), ruleG (arrRel Q C) := by
  have sl (Q : MyQ) (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) :
      Audit.A3262s6.IsSlice C S ↔ sliceG (arrRel Q C) S := by
    constructor
    · rintro ⟨h,f⟩
      exact ⟨h,fun _ _ ⟨a⟩ => f a⟩
    · rintro ⟨h,f⟩
      exact ⟨h,fun a => f _ _ ⟨a⟩⟩
  have so (Q : MyQ) (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) :
      StrictSourceSlice C S x ↔ srcG (arrRel Q C) S x := by
    constructor
    · rintro ⟨h,f,g⟩
      exact ⟨h,fun _ ⟨a⟩ => f a,fun _ ⟨a⟩ => g a⟩
    · rintro ⟨h,f,g⟩
      exact ⟨h,fun a => f _ ⟨a⟩,fun a => g _ ⟨a⟩⟩
  have si (Q : MyQ) (C : Set (Arr Q)) (S : Set (Q.V × ℤ)) (x : Q.V × ℤ) :
      StrictSinkSlice C S x ↔ snkG (arrRel Q C) S x := by
    constructor
    · rintro ⟨h,f,g⟩
      exact ⟨h,fun _ ⟨a⟩ => f a,fun _ ⟨a⟩ => g a⟩
    · rintro ⟨h,f,g⟩
      exact ⟨h,fun a => f _ ⟨a⟩,fun a => g _ ⟨a⟩⟩
  simp only [Audit.A3262s6.claim_1,sl,so,si,ruleG]
  constructor
  · intro h Q C S x g
    exact ⟨(h Q C S x).1 g,(h Q C S x).2 g⟩
  · intro h Q C S x
    exact ⟨fun g => (h Q C S x g).1,fun g => (h Q C S x g).2⟩

private theorem edge (Q : QuiverData) (C : Set Q.A) (u v : Q.V × ℤ) :
    rel Q C u v ↔ ∃ a : Q.A, Q.s a = u.1 ∧ Q.e a = v.1 ∧
    ((a ∈ C ∧ v.2 = u.2 - 1) ∨ (a ∉ C ∧ v.2 = u.2)) := by
  classical
  constructor
  · rintro ⟨⟨a,l⟩,rfl,rfl⟩
    refine ⟨a,rfl,rfl,?_⟩
    change (a ∈ C ∧ l - arrowGrade Q C a = l - 1) ∨ (a ∉ C ∧ l - arrowGrade Q C a = l)
    by_cases h : a ∈ C <;> simp [arrowGrade,h]
  · rintro ⟨a,p,q,g⟩
    refine ⟨(a,u.2),Prod.ext p rfl,Prod.ext q ?_⟩
    change u.2 - arrowGrade Q C a = v.2
    rcases g with ⟨h,r⟩ | ⟨h,r⟩ <;> simp [r,arrowGrade,h]

private def base (Q : MyQ) : QuiverData := ⟨Q.V, Arr Q, fun a => a.1, fun a => a.2.1⟩

private theorem down (Q : MyQ) (C : Set (Arr Q)) :
    arrRel Q C = rel (base Q) C := by
  funext u v
  apply propext
  refine Iff.trans ?_ (edge (base Q) C u v).symm
  constructor
  · rintro ⟨⟨a,h⟩⟩
    exact ⟨⟨u.1,v.1,a⟩,rfl,rfl,h⟩
  · rintro ⟨⟨x,y,a⟩,p,q,h⟩
    change x = u.1 at p
    change y = v.1 at q
    subst x
    subst y
    exact ⟨⟨a,h⟩⟩

private def fibres (Q : QuiverData) : MyQ := ⟨Q.V,fun x y => {a : Q.A // Q.s a = x ∧ Q.e a = y}⟩
private def overSet (Q : QuiverData) (C : Set Q.A) : Set (Arr (fibres Q)) :=
  {a | a.2.2.val ∈ C}

private theorem up (Q : QuiverData) (C : Set Q.A) :
    rel Q C = arrRel (fibres Q) (overSet Q C) := by
  funext u v
  apply propext
  refine Iff.trans (edge Q C u v) ?_
  constructor
  · rintro ⟨a,p,q,h⟩
    exact ⟨⟨⟨a,p,q⟩,h⟩⟩
  · rintro ⟨⟨⟨a,p,q⟩,h⟩⟩
    exact ⟨a,p,q,h⟩

theorem solution : Audit.A3262.claim_6 ↔ Audit.A3262s6.claim_1 := by
  rw [first,second]
  constructor
  · intro h Q C
    exact (congrArg ruleG (down Q C)).mpr (h _ _)
  · intro h Q C
    exact (congrArg ruleG (up Q C)).mpr (h _ _)

end Sub.S3262s6
