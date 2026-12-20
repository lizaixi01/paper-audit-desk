import Mathlib
import Audit.A5255
import Audit.A5255s31

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5255s31

-- Revalidation of the structural proof in Sub.S8394 originally submitted by ysuny1172.
open Audit.A5255
open Audit.A5255s31 (quotientN onGrid lowerProduct)

theorem gridEq (n : ℕ) (x : U) : Grid n x ↔ onGrid n x.val := by
  exact ⟨fun ⟨k,t,e⟩ => ⟨k,t,e.symm⟩,fun ⟨k,t,e⟩ => ⟨k,t,e.symm⟩⟩

theorem liftPoint {n : ℕ} (_hn : 0 < n) {x : ℝ} (p : onGrid n x) :
    ∃ u : U, u.val=x ∧ Grid n u := by
  obtain ⟨i,l,rfl⟩ := p
  exact ⟨tick n i,val_tick l,i,l,val_tick l⟩

theorem scaleEq {n : ℕ} (p : 0 < n) (x y : U) :
    lowerProduct n x.val y.val=(scaled n x y).val := by
  by_cases a : x < 1 ∧ y < 1
  · have b : x.val < 1 ∧ y.val < 1 := a
    rw [lowerProduct,ite_eq_left b,scale_val p a.1 a.2]
  have b : ¬(x.val < 1 ∧ y.val < 1) := a
  rw [lowerProduct,ite_eq_right b,scaled,capOne,ite_eq_right a]
  rcases le_total x y with l|l
  · rw [min_eq_left l,min_eq_left (show x.val ≤ y.val from l)]
  rw [min_eq_right l,min_eq_right (show y.val ≤ x.val from l)]

theorem failure {n : ℕ} (p : 0 < n) :
    ¬ClosedGrid n (scaled n) ↔
    ∃ x y, onGrid n x ∧ onGrid n y ∧ ¬onGrid n (lowerProduct n x y) := by
  constructor
  · intro t
    unfold ClosedGrid at t
    push Not at t
    obtain ⟨x,y,a,b,h⟩ := t
    exact ⟨_,_,(gridEq n x).mp a,(gridEq n y).mp b,
      by rw [scaleEq p,←gridEq];exact h⟩
  rintro ⟨x,y,a,b,h⟩ t
  obtain ⟨u,rfl,k⟩ := liftPoint p a
  obtain ⟨v,rfl,l⟩ := liftPoint p b
  rw [scaleEq p,←gridEq] at h
  exact h (t u v k l)

-- At every n the grid failure implies discontinuity, since at the
-- sole possible continuous index n=1 the unit grid is closed.
theorem coincident {n : ℕ} (p : 0 < n) :
    (¬IsCont (scaled n) ∧ ¬ClosedGrid n (scaled n)) ↔ ¬ClosedGrid n (scaled n) := by
  refine ⟨And.right,fun h => ⟨scale_discontinuous ?_,h⟩⟩
  by_contra! e
  rw [show n=1 by omega,scale_one] at h
  exact h product_one_closed

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5255.claim_31 ↔ Audit.A5255s31.claim_1 :=
  ⟨fun h n p => (failure p).mp ((coincident p).mp (h n p)),
    fun h n p => (coincident p).mpr ((failure p).mpr (h n p))⟩

end Sub.S5255s31
