import Mathlib
import Audit.A5255
import Audit.A5255s36

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5255s36

-- Revalidation of the structural proof in Sub.S8392 originally submitted by ysuny1172.
open Audit.A5255
open Audit.A5255s36 (quotientN onGrid inBlock)

theorem gridEq (n : ℕ) (x : U) : Grid n x ↔ onGrid n x.val := by
  exact ⟨fun ⟨k,t,e⟩ => ⟨k,t,e.symm⟩,fun ⟨k,t,e⟩ => ⟨k,t,e.symm⟩⟩

theorem liftPoint {n : ℕ} (_hn : 0 < n) {x : ℝ} (p : onGrid n x) :
    ∃ u : U, u.val=x ∧ Grid n u := by
  obtain ⟨i,l,rfl⟩ := p
  exact ⟨tick n i,val_tick l,i,l,val_tick l⟩

theorem segment (x : U) : x ∈ upPart.seg ↔ inBlock x.val := Iff.rfl

noncomputable def expected (x y : ℝ) := max (x+y-1) (1/3)
theorem output {x y : U} (p : x ∈ upPart.seg) (q : y ∈ upPart.seg) :
    (splitL x y).val=expected x.val y.val := by
  rw [split_high p.1 q.1,expected,max_comm]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5255.claim_36 ↔ Audit.A5255s36.claim_1 := by
  constructor
  · intro h n hn x y gx gy a b
    obtain ⟨u,rfl,p⟩ := liftPoint hn gx
    obtain ⟨v,rfl,q⟩ := liftPoint hn gy
    have r := (segment u).mpr a
    have s := (segment v).mpr b
    rcases (uHigh u).eq_or_lt with eu|eu
    · subst u
      exact ⟨_,gy,b,by change v.val=max (1+v.val-1) (1/3);rw [add_comm (1:ℝ),add_sub_cancel_right,max_eq_left (show 1/3 ≤ v.val from s.1)]⟩
    rcases (uHigh v).eq_or_lt with ev|ev
    · subst v
      exact ⟨_,gx,a,by change u.val=max (u.val+1-1) (1/3);rw [add_sub_cancel_right,max_eq_left (show 1/3 ≤ u.val from r.1)]⟩
    obtain ⟨z,g,_,m,e⟩ := h n hn u v p q eu ev r s
    obtain ⟨k,l⟩ := high_formula r s
    have j : splitL u v=z := (PartI.eq_phi k m).mp (l.trans e)
    exact ⟨_,(gridEq _ _).mp g,(segment _).mp m,by rw [←j];exact output r s⟩
  intro h n hn x y gx gy tx ty a b
  have t := (segment _).mp a
  have u := (segment _).mp b
  obtain ⟨z,g,_,e⟩ := h n hn _ _ ((gridEq _ _).mp gx) ((gridEq _ _).mp gy) t u
  have eq : z=(splitL x y).val := e.trans (output a b).symm
  obtain ⟨p,q⟩ := high_formula a b
  refine ⟨_,(gridEq n (splitL x y)).mpr (eq ▸ g),?_,p,q.symm⟩
  change (splitL x y).val < 1
  rw [split_high a.1 b.1]
  exact max_lt (by norm_num) (by linarith [show x.val < 1 from tx,show y.val < 1 from ty])

end Sub.S5255s36
