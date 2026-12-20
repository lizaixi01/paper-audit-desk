import Mathlib
import Audit.A5255
import Audit.A5255s34

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5255s34

-- Revalidation of the structural proof in Sub.S8395 originally submitted by ysuny1172.
open Audit.A5255
open Audit.A5255s34 (assoc basic triangular projectN discrete)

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

theorem blocksSame : rep splitL Audit.A5255s34.blocks := by
  intro x y
  unfold Audit.A5255s34.blocks
  by_cases p : x ≤ cut ∧ y ≤ cut
  · have h : max x.val y.val ≤ 1/3 :=
      max_le (show x.val ≤ 1/3 from p.1) (show y.val ≤ 1/3 from p.2)
    rw [ite_eq_left h,split_low p.1 p.2]
  have h : ¬max x.val y.val ≤ 1/3 := fun e => p (max_le_iff.mp e)
  rw [ite_eq_right h]
  by_cases q : cut ≤ x ∧ cut ≤ y
  · have t : (1:ℝ)/3 ≤ min x.val y.val := le_min q.1 q.2
    rw [ite_eq_left t,split_high q.1 q.2]
  have t : ¬(1:ℝ)/3 ≤ min x.val y.val := fun e => q (le_min_iff.mp e)
  rw [ite_eq_right t,splitL,ite_eq_right p,ite_eq_right q,minEq]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5255.claim_34 ↔ Audit.A5255s34.claim_1 := by
  exact ⟨fun h n p => (norms (roundtrip blocksSame n)).mp (h n p),
    fun h n p => (norms (roundtrip blocksSame n)).mpr (h n p)⟩

end Sub.S5255s34
