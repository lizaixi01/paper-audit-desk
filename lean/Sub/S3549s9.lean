import Mathlib
import Audit.A3549
import Audit.A3549s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3549s9

open Audit.A3549 Audit.A3549s9
open scoped nonZeroDivisors
variable {R B : Type} [CommRing R] [CommRing B]

private theorem descendRegular (A : Subring B) (a : A) (h : (a : B) ∈ B⁰) :
    a ∈ nonZeroDivisors A := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => Subtype.ext ?_
  apply mem_nonZeroDivisors_iff_right.mp h
  exact congrArg (fun y : A => (y : B)) hx

private theorem isTotal (A : Subring B)
    (hu : ∀ z ∈ B⁰, IsUnit z)
    (hd : ∀ x : B, ∃ s : A, IsUnit (s : B) ∧ x * (s : B) ∈ A) :
    IsFractionRing A B := by
  refine ⟨⟨?_,?_,?_⟩⟩
  · intro r
    apply hu
    refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
    change x * (r.val : B) = 0 at hx
    obtain ⟨s,hs,hxs⟩ := hd x
    let a : A := ⟨_,hxs⟩
    have ha : a * r.val = 0 := by
      apply Subtype.ext
      change x * (s : B) * (r.val : B) = (0 : B)
      rw [mul_right_comm,hx,zero_mul]
    have hz := mem_nonZeroDivisors_iff_right.mp r.property a ha
    apply hs.mul_right_cancel
    rw [zero_mul]
    exact congrArg (fun y : A => (y : B)) hz
  · intro x
    obtain ⟨s,hs,hxs⟩ := hd x
    exact ⟨(⟨_,hxs⟩,⟨s,descendRegular A s hs.mem_nonZeroDivisors⟩),rfl⟩
  · intro a b e
    exact ⟨1,congrArg (fun t : A => (1 : A) * t) (Subtype.ext e)⟩

private theorem prodRegular (R : Type) [CommRing R] (z : Tot R × Tot R)
    (h : z ∈ (Tot R × Tot R)⁰) : IsUnit z := by
  have m : ∀ a : Tot R, a ∈ (Tot R)⁰ → IsUnit a := by
    intro a ha
    rw [IsFractionRing.nonZeroDivisors_eq_isUnit R (Tot R)] at ha
    exact ha
  rw [mem_nonZeroDivisors_iff_right] at h
  refine Prod.isUnit_iff.mpr ⟨m _ ?_, m _ ?_⟩
  · refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
    exact congrArg Prod.fst (h (x,0) (Prod.ext hx (zero_mul _)))
  · refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
    exact congrArg Prod.snd (h (0,x) (Prod.ext (zero_mul _) hx))

variable (R : Type) [CommRing R] (E : Submodule R (Tot R))
  (hE : ∀ x ∈ E, ∀ y ∈ E, x * y ∈ E)

private theorem commonTotal (a : R) (ha : a ∈ R⁰) (he : algebraMap R (Tot R) a ∈ E)
    (A : Subring (Tot R × Tot R)) (hj : JoinRing R E hE ≤ A) :
    IsFractionRing A (Tot R × Tot R) := by
  let f := algebraMap R (Tot R)
  have hxy : ∀ x y : R, (f (x * a), f (y * a)) ∈ A := by
    intro x y
    apply hj
    refine ⟨x*a, (y-x) • f a, E.smul_mem _ he, ?_⟩
    apply Prod.ext
    · rfl
    · change f (y * a) = f (x*a) + (y-x) • f a
      rw [Algebra.smul_def]
      change f (y*a) = f (x*a) + f (y-x) * f a
      rw [map_sub,map_mul,map_mul]
      ring
  refine isTotal A (prodRegular R) ?_
  intro z
  obtain ⟨⟨p,s⟩,hp⟩ := IsLocalization.surj R⁰ z.1
  obtain ⟨⟨q,t⟩,hq⟩ := IsLocalization.surj R⁰ z.2
  change z.1 * f s.val = f p at hp
  change z.2 * f t.val = f q at hq
  let b := s.val * t.val
  let w := f (b*a)
  have hu : IsUnit w := IsLocalization.map_units (Tot R)
    (⟨b*a,(R⁰).mul_mem ((R⁰).mul_mem s.property t.property) ha⟩ : R⁰)
  refine ⟨⟨(w,w), hxy b b⟩,Prod.isUnit_iff.mpr ⟨hu,hu⟩,?_⟩
  have e : z * (w,w) = (f (p*t.val*a), f (q*s.val*a)) := by
    apply Prod.ext
    · change z.1 * f (s.val*t.val*a) = f (p*t.val*a)
      simp only [map_mul,← mul_assoc,hp]
    · change z.2 * f (s.val*t.val*a) = f (q*s.val*a)
      rw [mul_comm s.val t.val]
      simp only [map_mul,← mul_assoc,hq]
  change z * (w,w) ∈ A
  rw [e]
  exact hxy _ _

private theorem inclJoin : JoinRing R E hE ≤ ProdRing R E hE := by
  rintro x ⟨r,y,hy,rfl⟩
  exact ⟨r,r,y,hy,rfl⟩

private theorem completeAsSet (A : Subring B) [IsFractionRing A B] :
    ((completeIntegralClosure A B).toSubring : Set B) = CompleteIntClosSet A := by
  ext x
  change IsAlmostIntegral A x ↔ ∃ d : B, d ∈ A ∧ d ∈ B⁰ ∧ ∀ n : ℕ, d * x ^ n ∈ A
  constructor
  · rintro ⟨d,hd,h⟩
    have hu : IsUnit (d : B) := IsLocalization.map_units B (⟨d,hd⟩ : nonZeroDivisors A)
    refine ⟨d,d.property,hu.mem_nonZeroDivisors,fun n => ?_⟩
    obtain ⟨r,hr⟩ := h n
    change (r : B) = (d : B) * x^n at hr
    rw [← hr]
    exact r.property
  · rintro ⟨d,hd,hreg,h⟩
    exact ⟨⟨d,hd⟩,descendRegular A ⟨d,hd⟩ hreg,fun n => ⟨⟨_,h n⟩,rfl⟩⟩

private theorem samePlus : RPlusE R E hE = RplusRing R E hE := by
  ext z
  rfl

private theorem sameFinite :
    Module.Finite R (RPlusESubalgebra R E hE) ↔ Module.Finite R (RplusSub R E) := by
  have he : (RPlusESubalgebra R E hE).toSubmodule = RplusSub R E := by
    ext z
    rw [RplusSub, Submodule.mem_sup]
    constructor
    · rintro ⟨r,e,he,hz⟩
      exact ⟨_,Submodule.mem_map.mpr ⟨r,Submodule.mem_top,rfl⟩,e,he,hz.symm⟩
    · rintro ⟨x,hx,e,he,rfl⟩
      obtain ⟨r,_,rfl⟩ := Submodule.mem_map.mp hx
      exact ⟨r,e,he,rfl⟩
  rw [← he]
  rfl

private theorem sameJoin : RJoinEInTR R E hE = JoinRing R E hE := by
  ext p
  constructor
  · rintro ⟨x,y,hy,h₁,h₂⟩
    exact ⟨x,y,hy,Prod.ext h₁ h₂⟩
  · rintro ⟨x,y,hy,rfl⟩
    exact ⟨x,y,hy,rfl,rfl⟩

private theorem sameProd : RProdRPlusEInTR R E hE = ProdRing R E hE := by
  ext p
  constructor
  · rintro ⟨⟨x,hx⟩,y,z,hz,hy⟩
    exact ⟨x,y,z,hz,Prod.ext hx.symm hy⟩
  · rintro ⟨x,y,z,hz,rfl⟩
    exact ⟨⟨x,rfl⟩,y,z,hz,rfl⟩

private theorem sameDiag : RDiagEInTR R = DiagRing R := by
  ext p
  constructor
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,Prod.ext hx.symm hy.symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl,rfl⟩

private theorem setClosure (A : Subring B) :
    ((integralClosure A B).toSubring : Set B) = IntClosSet A.subtype := rfl

private theorem prodClosure (S : Subring (Tot R)) :
    ((integralClosure R (Tot R)).toSubring.prod
      (integralClosure S (Tot R)).toSubring : Set (Tot R × Tot R)) =
    IntClosSet (algebraMap R (Tot R)) ×ˢ IntClosSet S.subtype := rfl

private theorem splitClosures {X : Type} (A C D K : Set X) (p : Prop) :
    (A = C ∧ C = K ∧ (p → D = K)) ↔
      (A = K ∧ C = K ∧ (p → D = K)) :=
  ⟨fun h => ⟨h.1.trans h.2.1,h.2⟩,fun h => ⟨h.1.trans h.2.1.symm,h.2⟩⟩

private theorem regularPair (A C : Subring B) (hA : IsFractionRing A B)
    (hC : IsFractionRing C B) :
    (IsFractionRing A B ∧ IsFractionRing C B ∧
      (completeIntegralClosure A B).toSubring = (completeIntegralClosure C B).toSubring) ↔
    (Nonempty (Tot A ≃+* B) ∧ Nonempty (Tot C ≃+* B) ∧
      CompleteIntClosSet C = CompleteIntClosSet A) := by
  have e : (completeIntegralClosure A B).toSubring =
      (completeIntegralClosure C B).toSubring ↔
      CompleteIntClosSet C = CompleteIntClosSet A := by
    rw [← SetLike.coe_set_eq, completeAsSet, completeAsSet, eq_comm]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨⟨(IsLocalization.algEquiv (nonZeroDivisors A) (Tot A) B).toRingEquiv⟩,
      ⟨(IsLocalization.algEquiv (nonZeroDivisors C) (Tot C) B).toRingEquiv⟩,e.mp h⟩
  · exact fun h => ⟨hA,hC,e.mpr h.2.2⟩

theorem solution : Audit.A3549.claim_9 ↔ Audit.A3549s9.claim_1 := by
  unfold Audit.A3549.claim_9 Audit.A3549s9.claim_1
  refine forall_congr' fun S => forall_congr' fun inst => forall_congr' fun F =>
    forall_congr' fun hF => ?_
  rw [sameJoin S F hF, sameProd S F hF, sameFinite S F hF, sameDiag S, samePlus S F hF]
  apply and_congr
  · simp only [← SetLike.coe_set_eq (A := Subring (Tot S × Tot S)), setClosure,
      prodClosure]
    exact splitClosures _ _ _ _ _
  · have condition : (∃ x ∈ ECapR S F, x ∈ S⁰) ↔
        (∃ x : S, x ∈ S⁰ ∧ algebraMap S (Tot S) x ∈ F) :=
      ⟨fun ⟨x,hx,h⟩ => ⟨x,h,hx⟩,fun ⟨x,h,hx⟩ => ⟨x,hx,h⟩⟩
    rw [condition]
    apply imp_congr_right
    rintro ⟨a,ha,he⟩
    exact regularPair _ _ (commonTotal S F hF a ha he _ le_rfl)
      (commonTotal S F hF a ha he _ (inclJoin S F hF))

end Sub.S3549s9
