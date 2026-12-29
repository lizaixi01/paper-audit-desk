import Mathlib
import Audit.A3837
import Audit.A3837s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3837s19

open Real Set Audit.A3837 Audit.A3837s19

private theorem center_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 ≤ auxC x y ∧ |x-y|/2 ≤ auxC x y - 1 := by
  unfold auxC
  have a : |x-y| ≤ x+y-2 := abs_le.mpr ⟨by linarith,by linarith⟩
  constructor <;> linarith

private theorem qpos {x y t : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (ht : 1 ≤ t) :
    0 < auxQ x y t := by
  have hd : 0 < x+y-1 := by linarith
  exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg
    (div_nonneg (by linarith) hd.le) (Real.log_nonneg ht))

private theorem nonnegR {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hs : ∀ t : ℝ, 0 ≤ t → t ≤ auxC x y-1 → deriv (auxP x y) t ≤ 0) : 0 ≤ auxR x y := by
  let c := auxC x y
  have hb := (center_le hx hy).2
  have hloc (t : ℝ) (ht : t ∈ Icc 0 (c-1)) : 1 ≤ c-t ∧ 1 ≤ c+t :=
    ⟨by linarith [ht.2],by linarith [ht.1,ht.2]⟩
  have hdif (t : ℝ) (ht : t ∈ Icc 0 (c-1)) : DifferentiableAt ℝ (auxP x y) t := by
    obtain ⟨ha,hb'⟩ := hloc t ht
    have ha' : c-t ≠ 0 := by linarith
    have hb'' : c+t ≠ 0 := by linarith
    change DifferentiableAt ℝ (fun u => log (auxQ x y (c-u)) + log (auxQ x y (c+u))) t
    refine DifferentiableAt.add (DifferentiableAt.log ?_ (qpos hx hy ha).ne')
      (DifferentiableAt.log ?_ (qpos hx hy hb').ne')
    · unfold auxQ
      fun_prop (disch := assumption)
    · unfold auxQ
      fun_prop (disch := assumption)
  have ha : AntitoneOn (auxP x y) (Icc 0 (c-1)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hdif t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hdif t (interior_subset ht)).differentiableWithinAt
    · exact fun t ht => hs t (interior_subset ht).1 (interior_subset ht).2
  have eval (t : ℝ) (ht : t ∈ Icc 0 (c-1)) :
      exp (auxP x y t) = auxQ x y (c-t) * auxQ x y (c+t) := by
    unfold auxP
    rw [Real.exp_add, Real.exp_log (qpos hx hy (hloc t ht).1), Real.exp_log (qpos hx hy (hloc t ht).2)]
  have b1 : |x-y|/2 ∈ Icc 0 (c-1) := ⟨by positivity,hb⟩
  have b2 : c-1 ∈ Icc 0 (c-1) := ⟨b1.1.trans b1.2,le_rfl⟩
  have v := Real.exp_le_exp.mpr (ha b1 b2 hb)
  rw [eval _ b2,eval _ b1,show c-(c-1)=1 by ring,show c+(c-1)=x+y-1 by unfold c auxC;ring,
    show auxQ x y 1=1 by simp [auxQ],one_mul,show auxQ x y (x+y-1) = 1 + log (x+y-1) by
      rw [auxQ,div_self (by linarith : x+y-1 ≠ 0),one_mul]] at v
  apply sub_nonneg.mpr
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),show c-(-(x-y))/2=x by unfold c auxC;ring,
      show c+(-(x-y))/2=y by unfold c auxC;ring] at v
    exact v
  · rw [abs_of_nonneg (sub_nonneg.mpr h),show c-(x-y)/2=y by unfold c auxC;ring,
      show c+(x-y)/2=x by unfold c auxC;ring,mul_comm] at v
    exact v

private theorem num (x y t : ℝ) : auxNum x y t = balSlope (auxC x y) t := by
  unfold auxNum balSlope gammaL
  ring

private theorem den (x y t : ℝ) : auxDen x y t = balance (auxC x y) t := by
  unfold auxDen balance qraw
  ring

private theorem formula (x y : ℝ) : auxP x y =
    (fun t => log (1+(auxC x y-t)/(2*auxC x y-1)*log (auxC x y-t)) +
      log (1+(auxC x y+t)/(2*auxC x y-1)*log (auxC x y+t))) := by
  funext t
  simp only [auxP,auxQ,show 2*auxC x y=x+y by unfold auxC;ring]

theorem solution : Audit.A3837.claim_19 ↔ Audit.A3837s19.claim_1 := by
  constructor
  · intro h x y hx hy
    obtain ⟨hc,hb⟩ := center_le hx hy
    obtain ⟨z,e,b,s⟩ := h (auxC x y) hc
    have slope (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ auxC x y-1) : deriv (auxP x y) t ≤ 0 := by
      obtain ⟨u,v,w,r⟩ := b t ⟨ht,hu⟩
      rw [formula,w]
      exact div_nonpos_of_nonpos_of_nonneg (v.trans u) r.le
    refine ⟨hc,hb,?_,?_,?_,?_,z,e,fun t ht hu => (b t ⟨ht,hu⟩).1,slope,nonnegR hx hy slope⟩
    · intro t ht hu
      rw [num,den,formula]
      exact (b t ⟨ht,hu⟩).2.2.1
    · intro t ht hu
      rw [den]
      exact (b t ⟨ht,hu⟩).2.2.2
    · intro t ht hu
      rw [num]
      exact (b t ⟨ht.le,hu⟩).2.1
    · intro t ht hu
      refine ⟨?_,?_,s t ⟨ht,hu⟩⟩
      · nlinarith
      · nlinarith
  · intro h c hc
    obtain ⟨_,_,hd,hb,hn,hs,hz,he,hg,_,_⟩ := h c c hc hc
    have eq : auxC c c = c := by unfold auxC;ring
    have eg : auxGamma c c = gammaL c := by
      funext t
      rw [auxGamma,eq,gammaL]
    simp only [num,den,formula,eg,auxGammaSecondFormula,eq] at hd hb hn hs hz he hg
    refine ⟨hz,he,?_,?_⟩
    · rintro t ⟨ht,hu⟩
      refine ⟨hg t ht hu,?_,hd t ht hu,hb t ht hu⟩
      rcases ht.eq_or_lt with rfl|ht'
      · simp [balSlope]
      · exact hn t ht' hu
    · rintro t ⟨ht,hu⟩
      exact (hs t ht hu).2.2

end Sub.S3837s19
