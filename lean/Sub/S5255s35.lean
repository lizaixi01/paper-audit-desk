import Mathlib
import Audit.A5255
import Audit.A5255s35

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5255s35

-- Revalidation of the structural proof in Sub.S8391 originally submitted by ysuny1172.
open Audit.A5255
open Audit.A5255s35 (quotientN onGrid inBlock)

theorem gridEq (n : ℕ) (x : U) : Grid n x ↔ onGrid n x.val := by
  exact ⟨fun ⟨k,t,e⟩ => ⟨k,t,e.symm⟩,fun ⟨k,t,e⟩ => ⟨k,t,e.symm⟩⟩

theorem liftPoint {n : ℕ} (_hn : 0 < n) {x : ℝ} (p : onGrid n x) :
    ∃ u : U, u.val=x ∧ Grid n u := by
  obtain ⟨i,l,rfl⟩ := p
  exact ⟨tick n i,val_tick l,i,l,val_tick l⟩

theorem segment (x : U) : x ∈ lowPart.seg ↔ inBlock x.val := Iff.rfl

noncomputable def expected (x y : ℝ) := max 0 (x+y-1/3)
theorem output {x y : U} (p : x ∈ lowPart.seg) (q : y ∈ lowPart.seg) :
    (splitL x y).val=expected x.val y.val := by
  exact split_low p.2 q.2

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5255.claim_35 ↔ Audit.A5255s35.claim_1 := by
  constructor
  · intro h n hn x y gx gy a b
    obtain ⟨u,rfl,p⟩ := liftPoint hn gx
    obtain ⟨v,rfl,q⟩ := liftPoint hn gy
    have r := (segment u).mpr a
    have s := (segment v).mpr b
    rcases (uHigh u).eq_or_lt with eu|eu
    · subst u
      exact ⟨_,gy,b,(not_le.mpr cut_lt r.2).elim⟩
    rcases (uHigh v).eq_or_lt with ev|ev
    · subst v
      exact ⟨_,gx,a,(not_le.mpr cut_lt s.2).elim⟩
    obtain ⟨z,g,_,m,e⟩ := h n hn u v p q eu ev r s
    obtain ⟨k,l⟩ := low_formula r s
    have j : splitL u v=z := (PartI.eq_phi k m).mp (l.trans e)
    exact ⟨_,(gridEq _ _).mp g,(segment _).mp m,by rw [←j];exact output r s⟩
  intro h n hn x y gx gy tx ty a b
  have t := (segment _).mp a
  have u := (segment _).mp b
  obtain ⟨z,g,_,e⟩ := h n hn _ _ ((gridEq _ _).mp gx) ((gridEq _ _).mp gy) t u
  have eq : z=(splitL x y).val := e.trans (output a b).symm
  obtain ⟨p,q⟩ := low_formula a b
  refine ⟨_,(gridEq n (splitL x y)).mpr (eq ▸ g),?_,p,q.symm⟩
  exact p.2.trans_lt cut_lt

end Sub.S5255s35
