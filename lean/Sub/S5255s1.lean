import Mathlib
import Audit.A5255
import Audit.A5255s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5255s1

-- Revalidation of the structural proof in Sub.S8389 originally submitted by ysuny1172.
open Audit.A5255
open Audit.A5255s1 (assoc basic triangular projectN discrete)

def rep (T : Op) (R : ℝ → ℝ → ℝ) :=
  ∀ x y : U, R x.val y.val=(T x y).val

theorem structural {T R} (a : rep T R) : BasicN T ↔ basic R := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro x y p q
      let i : U := ⟨x,p⟩
      let j : U := ⟨y,q⟩
      rw [show R x y=_ from a i j,show R y x=_ from a j i,h.comm]
      exact ⟨(T j i).property,rfl⟩
    · intro x y z p q t l
      rw [show R x y=_ from a ⟨x,p⟩ ⟨y,q⟩,show R x z=_ from a ⟨x,p⟩ ⟨z,t⟩]
      exact h.mono _ (show (⟨y,q⟩ : U) ≤ ⟨z,t⟩ from l)
    intro x p
    rw [show R x 1=_ from a ⟨x,p⟩ 1,show R 1 x=_ from a 1 ⟨x,p⟩,h.one,h.oneLeft]
    exact ⟨rfl,rfl⟩
  rintro ⟨comm,mono,unit⟩
  constructor
  · intro x y
    apply Subtype.ext
    rw [←a,←a]
    exact (comm _ _ x.property y.property).2
  · intro x y z l
    change (T x y).val ≤ (T x z).val
    rw [←a,←a]
    exact mono _ _ _ x.property y.property z.property l
  intro x
  apply Subtype.ext
  rw [←a]
  exact (unit _ x.property).1

theorem associative {T R} (a : rep T R) : Assoc T ↔ assoc R := by
  constructor
  · intro h x y z p q r
    let i : U := ⟨x,p⟩
    let j : U := ⟨y,q⟩
    let k : U := ⟨z,r⟩
    change R (R i.val j.val) k.val=R i.val (R j.val k.val)
    rw [a,a,a,a,h]
  intro h x y z
  have e := h _ _ _ x.property y.property z.property
  rw [a,a,a,a] at e
  exact Subtype.ext e

theorem norms {T R} (a : rep T R) : NormT T ↔ triangular R :=
  ⟨fun h => ⟨(structural a).mp h.toBasicN,(associative a).mp h.assoc⟩,
   fun h => ⟨(structural a).mpr h.1,(associative a).mpr h.2⟩⟩

theorem projectEq (n : ℕ) (x : U) : projectN n x.val=(dn n x).val := by
  rw [val_dn,rankN,projectN,←Int.natCast_floor_eq_floor (mul_nonneg
    (Nat.cast_nonneg n) x.property.1),Int.cast_natCast]

theorem minEq (x y : U) : min x.val y.val=(min x y).val := by
  rcases le_total x y with l|l
  · rw [min_eq_left l,min_eq_left (show x.val ≤ y.val from l)]
  rw [min_eq_right l,min_eq_right (show y.val ≤ x.val from l)]

theorem roundtrip {T R} (a : rep T R) (n : ℕ) : rep (disc n T) (discrete n R) := by
  intro x y
  by_cases h : x < 1 ∧ y < 1
  · have t : x.val < 1 ∧ y.val < 1 := h
    rw [discrete,ite_eq_left t,disc_mid h.1 h.2,projectEq,projectEq,a,projectEq]
  have t : ¬(x.val < 1 ∧ y.val < 1) := h
  rw [discrete,ite_eq_right t,disc,capOne,ite_eq_right h,minEq]

noncomputable def extendU (T : Op) (x y : ℝ) := (T (toU x) (toU y)).val
theorem extension (T : Op) : rep T (extendU T) := by
  intro x y
  rw [extendU,toU_val,toU_val]

noncomputable def bundle (R : ℝ → ℝ → ℝ) (a : basic R) : Op :=
  fun x y => ⟨R x.val y.val,(a.1 _ _ x.property y.property).1⟩
theorem bundled (R) (a : basic R) : rep (bundle R a) R := fun _ _ => rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5255.claim_1 ↔ Audit.A5255s1.claim_1 := by
  constructor
  · rintro ⟨a,n,T,p,h,k⟩
    refine ⟨?_,n,p,extendU T,(norms (extension T)).mp h,?_⟩
    · intro m l R b
      have e := bundled R b.1
      exact (structural (roundtrip e _)).mp (a m _ l ((norms e).mpr b))
    exact fun s => k ((associative (roundtrip (extension T) _)).mpr s)
  rintro ⟨a,n,p,R,h,k⟩
  have e := bundled R h.1
  refine ⟨?_,n,_,p,(norms e).mpr h,fun v => k ((associative (roundtrip e _)).mp v)⟩
  intro m T l b
  exact (structural (roundtrip (extension T) m)).mpr
    (a _ l _ ((norms (extension T)).mp b))

end Sub.S5255s1
