import Mathlib
import Audit.A5820

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8080

open Audit.A5820 Module
open scoped Classical
abbrev Q := Quaternion ℝ
variable {l r u v : Q}

theorem imaginary (h : isPureUnit l) : l.re=0 := by
  apply Quaternion.sq_eq_neg_normSq.mp
  rw [sq,h.1,Quaternion.normSq_eq_norm_mul_self,h.2]
  simp

theorem anticommuting (h : isPureUnit l) :
    ∃ b : Q, b≠0 ∧ b*l = -(l*b) := by
  have real := imaginary h
  by_cases z : l.imI = 0 ∧ l.imJ = 0
  · refine ⟨⟨0,1,0,0⟩,?_,?_⟩
    · intro eq
      have := congrArg (fun x : Q => x.imI) eq
      norm_num at this
    · ext <;> simp [real,z.1,z.2]
  · refine ⟨⟨0,-l.imJ,l.imI,0⟩,?_,?_⟩
    · intro eq
      have i := congrArg (fun x : Q => x.imI) eq
      have j := congrArg (fun x : Q => x.imJ) eq
      simp at i j
      exact z ⟨j,i⟩
    · ext <;> simp [real] <;> ring

theorem applyLR (l r x : Q) : invLR l r x = -l*(x*r) := rfl

theorem involution (hl : isPureUnit l) (hr : isPureUnit r) (x : Q) :
    invLR l r (invLR l r x) = x := by
  rw [applyLR,applyLR,mul_assoc (-l) (x*r),←mul_assoc (-l) (-l),
    neg_mul_neg,hl.1,mul_assoc x,hr.1]
  simp

theorem negates {b : Q} (hb : b*l = -(l*b)) (r x : Q) :
    invLR l r (b*x)=-(b*invLR l r x) := by
  simp only [applyLR,neg_mul,mul_neg,neg_neg]
  rw [←mul_assoc b l,hb,neg_mul,mul_assoc,mul_assoc]

theorem posSpace (l r x : Q) : x∈planeOf l r ↔ invLR l r x=x := by
  rw [planeOf,LinearMap.mem_ker,LinearMap.sub_apply,one_apply_eq_self,sub_eq_zero]

theorem negSpace (hl : isPureUnit l) (hr : isPureUnit r) (x : Q) :
    x∈LinearMap.range (invLR l r-1) ↔ invLR l r x = -x := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [LinearMap.sub_apply,one_apply_eq_self,map_sub,involution hl hr,neg_sub]
  · intro e
    refine ⟨(-1/2:ℝ) • x,?_⟩
    rw [LinearMap.sub_apply,one_apply_eq_self,map_smul,e]
    rw [smul_neg,←neg_smul,←sub_smul]
    norm_num

-- Left multiplication by a nonzero anticommuting quaternion exchanges
-- the fixed and negated spaces. Rank-nullity gives dimension two.
theorem planeDimension (hl : isPureUnit l) (hr : isPureUnit r) :
    finrank ℝ (planeOf l r)=2 := by
  obtain ⟨b,pb,hb⟩ := anticommuting hl
  have inj : Function.Injective (leftMul b) :=
    fun x y e => mul_left_cancel₀ pb (show b*x=b*y from e)
  let U := planeOf l r
  let W := LinearMap.range (invLR l r-1)
  have uw : U.map (leftMul b) ≤ W := by
    rintro _ ⟨x,hx,rfl⟩
    change b*x ∈ W
    apply (negSpace hl hr _).mpr
    rw [negates hb,(posSpace _ _ _).mp hx]
  have wu : W.map (leftMul b) ≤ U := by
    rintro _ ⟨x,hx,rfl⟩
    change b*x ∈ U
    apply (posSpace _ _ _).mpr
    rw [negates hb,(negSpace hl hr _).mp hx,mul_neg,neg_neg]
  have uv := (Submodule.equivMapOfInjective (leftMul b) inj U).finrank_eq.trans_le
    (Submodule.finrank_mono uw)
  have vu := (Submodule.equivMapOfInjective (leftMul b) inj W).finrank_eq.trans_le
    (Submodule.finrank_mono wu)
  have dim : finrank ℝ W+finrank ℝ U=4 :=
    (invLR l r-1).finrank_range_add_finrank_ker.trans Quaternion.finrank_eq_four
  change finrank ℝ U=2
  omega

theorem pureOf (x : Q) (p : x.re=0) (h : ‖x‖=1) : isPureUnit x := by
  refine ⟨?_,h⟩
  rw [←sq,Quaternion.sq_eq_neg_normSq.mpr p,Quaternion.normSq_eq_norm_mul_self,h]
  simp

-- Construct the two imaginary units from an orthonormal frame u,v.
-- The identities l u = v = u r show directly that the plane is fixed.
theorem frame (hu : ‖u‖=1) (hv : ‖v‖=1) (perp : inner ℝ v u=0) :
    ∃ l r : Q, isPureUnit l ∧ isPureUnit r ∧ u∈planeOf l r ∧ v∈planeOf l r := by
  let l := v*star u
  let r := star u*v
  have pl : l.re=0 := (Quaternion.inner_def v u).symm.trans perp
  have pr : r.re=0 := by
    apply Eq.trans _ pl
    unfold r l
    rw [Quaternion.re_mul,Quaternion.re_mul]
    ring
  have hl := pureOf l pl (by rw [show l=v*star u from rfl,norm_mul,Quaternion.norm_star,hu,hv,one_mul])
  have hr := pureOf r pr (by rw [show r=star u*v from rfl,norm_mul,Quaternion.norm_star,hu,hv,one_mul])
  have a : l*u=v := by
    unfold l
    rw [mul_assoc,Quaternion.star_mul_self,Quaternion.normSq_eq_norm_mul_self,hu]
    simp
  have b : u*r=v := by
    unfold r
    rw [←mul_assoc,Quaternion.self_mul_star,Quaternion.normSq_eq_norm_mul_self,hu]
    simp
  have c : l*v = -u := by rw [←a,←mul_assoc,hl.1,neg_one_mul]
  have d : v*r = -u := by rw [←b,mul_assoc,hr.1,mul_neg_one]
  refine ⟨l,r,hl,hr,?_,?_⟩
  · rw [posSpace,applyLR,b,neg_mul,c,neg_neg]
  · rw [posSpace,applyLR,d,neg_mul_neg,a]

theorem onto (P : Submodule ℝ Q) (dim : finrank ℝ P=2) :
    ∃ l r : Q, isPureUnit l ∧ isPureUnit r ∧ planeOf l r=P := by
  let b := (stdOrthonormalBasis ℝ P).reindex (finCongr dim)
  have perp : inner ℝ (b 1 : Q) (b 0 : Q)=0 :=
    (P.coe_inner _ _).symm.trans (b.inner_eq_zero (by decide : (1:Fin 2)≠0))
  obtain ⟨l,r,hl,hr,left,right⟩ := frame (u:=(b 0 : Q)) (v:=(b 1 : Q))
    (b.norm_eq_one _) (b.norm_eq_one _) perp
  refine ⟨l,r,hl,hr,Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_
    (dim.trans (planeDimension hl hr).symm))⟩
  intro x hx
  have e := congrArg P.subtype (b.sum_repr ⟨x,hx⟩)
  rw [Fin.sum_univ_two,map_add,map_smul,map_smul] at e
  exact (show P.subtype ⟨x,hx⟩ ∈ planeOf l r from e ▸
    (planeOf l r).add_mem ((planeOf l r).smul_mem _ left) ((planeOf l r).smul_mem _ right))

theorem prove_claim_1 : Audit.A5820.claim_1 := by
  refine ⟨fun _ _ => planeDimension,onto,?_⟩
  intro l r
  ext x
  rw [posSpace,posSpace,applyLR,applyLR]
  simp

end Sub.S8080
