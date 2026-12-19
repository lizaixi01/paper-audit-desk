import Mathlib
import Audit.A7056

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8281

open Audit.A7056

-- arXiv 1302.0378v1, the displayed C-type hypotheses before
-- Theorem 6.1 use Im z ≥ 0 for the exponential growth bound.
-- This example is entire and uses strictly positive constants.
-- It concerns only that printed choice of half-plane.
noncomputable def phase (z : ℂ) := Complex.exp (z*(2*Real.pi*Complex.I))
noncomputable def witness (z : ℂ) := (phase z-1)*Complex.exp (-phase z)

theorem upperBound (z : ℂ) (hz : 0 ≤ z.im) : ‖witness z‖ ≤ 2*Real.exp 1 := by
  have p : ‖phase z‖ ≤ 1 := by
    rw [phase,Complex.norm_exp,Real.exp_le_one_iff,←mul_assoc,Complex.mul_I_re]
    simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.re_ofNat,Complex.im_ofNat,
      mul_zero,zero_mul,add_zero,zero_add]
    apply neg_nonpos.mpr
    apply mul_nonneg hz
    simp [Complex.mul_re,Real.pi_pos.le]
  rw [witness,norm_mul,Complex.norm_exp]
  apply mul_le_mul _ _ (Real.exp_pos _).le (by norm_num)
  · exact (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  · exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rw [norm_neg];exact p))

theorem verticalBound (y : ℝ) : ‖witness (y*Complex.I)‖ ≤ 1 := by
  let t := Real.exp (-(2*Real.pi*y))
  have axis : phase (y*Complex.I)=(t:ℂ) := by
    rw [phase,show t=Real.exp (-(2*Real.pi*y)) from rfl,Complex.ofReal_exp]
    push_cast
    congr 1
    linear_combination (2*Real.pi*y)*Complex.I_sq
  rw [witness,axis,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.ofReal_re,
    Real.exp_neg,←div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [one_mul]
  apply (norm_sub_le _ _).trans
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ t from (Real.exp_pos _).le),norm_one]
  exact Real.add_one_le_exp _

theorem printedType : CType witness := by
  refine ⟨?_,⟨1,2*Real.exp 1,by norm_num,by positivity,?_⟩,
    ⟨1,1,by norm_num,by linarith [Real.pi_gt_three],by norm_num,?_⟩⟩
  · unfold witness phase
    fun_prop
  · intro z hz
    exact (upperBound z hz).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity)))
  · intro y
    rw [one_mul,one_mul]
    exact (verticalBound y).trans (Real.one_le_exp_iff.mpr (abs_nonneg _))

theorem refute_claim_6 : ¬ Audit.A7056.claim_6 := by
  intro h
  have zeros (n : ℕ) (_ : 1≤n) : witness n=0 := by
    rw [witness,phase,Complex.exp_nat_mul_two_pi_mul_I,sub_self,zero_mul]
  have impossible := h witness printedType zeros (1/2) (by norm_num)
  have half : phase (1/2)= -1 := by
    rw [phase,show (1/2:ℂ)*(2*Real.pi*Complex.I)=Real.pi*Complex.I by ring,Complex.exp_pi_mul_I]
  rw [witness,half] at impossible
  exact mul_ne_zero (by norm_num) (Complex.exp_ne_zero _) impossible

open MeasureTheory
open scoped Interval

-- Lemma 3.4, word (3,1,0), b=x=1. The tail H(1,0) is regular
-- across 1: log t/(1-t) is bounded there and log is integrable
-- at 0. In particular none of the following steps uses a value
-- assigned to a divergent integral.
noncomputable def tailKernel (t : ℝ) := 1/(1-t)*Real.log t
noncomputable def firstTail (x : ℝ) := ∫ t in (0:ℝ)..x, tailKernel t

theorem kernelSmall {t : ℝ} (h : 1/2 ≤ t) : ‖tailKernel t‖ ≤ 2 := by
  have pt : 0 < t := by linarith
  by_cases one : t=1
  · simp [tailKernel,one]
  have u := Real.log_le_sub_one_of_pos pt
  have l := Real.log_le_sub_one_of_pos (inv_pos.mpr pt)
  rw [Real.log_inv,inv_eq_one_div] at l
  have l' := (le_div_iff₀ pt).mp (le_sub_iff_add_le.mp l)
  have bd : |Real.log t| ≤ 2*|1-t| := by
    rcases lt_or_gt_of_ne one with lo|hi
    · rw [abs_of_pos (sub_pos.mpr lo)]
      have p := mul_nonneg (sub_nonneg.mpr h) (neg_nonneg.mpr (Real.log_nonpos pt.le lo.le))
      exact abs_le.mpr ⟨by nlinarith,by linarith⟩
    · rw [abs_of_neg (sub_neg.mpr hi)]
      exact abs_le.mpr ⟨by linarith [Real.log_nonneg hi.le],by linarith⟩
  rw [tailKernel,Real.norm_eq_abs,one_div,inv_mul_eq_div,abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm one)))).mpr bd

theorem kernelInt : IntervalIntegrable tailKernel volume 0 2 := by
  apply IntervalIntegrable.trans (b:=1/2)
  · have c : ContinuousOn (fun t : ℝ => 1/(1-t)) [[(0:ℝ),1/2]] := by
      apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
      intro t ht
      change (1:ℝ)-t ≠ 0
      linarith [ht.2]
    unfold tailKernel
    simpa only [mul_comm] using
      (intervalIntegral.intervalIntegrable_log'.mul_continuousOn c)
  · have bounded : IntervalIntegrable (fun _ : ℝ => (2:ℝ)) volume (1/2) 2 :=
      intervalIntegrable_const
    apply bounded.mono_fun
    · unfold tailKernel
      exact (show Measurable (fun t : ℝ => 1/(1-t)*Real.log t) by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at ht
      simpa using kernelSmall ht.1.le

theorem primitive {f : ℝ → ℝ} {a : ℝ} (pa : 0≤a) (h : IntervalIntegrable f volume 0 a) :
    ContinuousOn (fun x => ∫ t in (0:ℝ)..x, f t) (Set.Icc 0 a) := by
  have ok : IntegrableOn f [[0,a]] volume := by
    rw [Set.uIcc_of_le pa]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le pa).mp h
  simpa only [Set.uIcc_of_le pa] using intervalIntegral.continuousOn_primitive_interval ok

theorem tailDecreases (x : ℝ) (hx : x∈Set.Icc (1:ℝ) 2) : firstTail x ≤ firstTail 1 := by
  have left : IntervalIntegrable tailKernel volume 0 1 :=
    kernelInt.mono_set (by simp [Set.uIcc_of_le,Set.Icc_subset_Icc_iff])
  have right : IntervalIntegrable tailKernel volume 1 x := by
    apply kernelInt.mono_set
    rw [Set.uIcc_of_le hx.1,Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact Set.Icc_subset_Icc zero_le_one hx.2
  have down : (∫ t in (1:ℝ)..x, tailKernel t) ≤ ∫ _ in (1:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_mono_on hx.1 right intervalIntegrable_const
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos zero_le_one (sub_nonpos.mpr ht.1))
      (Real.log_nonneg ht.1)
  unfold firstTail
  rw [←intervalIntegral.integral_add_adjacent_intervals left right]
  simpa using down

noncomputable def negTail (x : ℝ) := ∫ t in (0:ℝ)..x, 1/(1+t)
noncomputable def ratioTail (t : ℝ) := 1/t*negTail t
noncomputable def doubleTail (x : ℝ) := ∫ t in (0:ℝ)..x, ratioTail t

theorem negContinuous : ContinuousOn (fun t : ℝ => 1/(1+t)) (Set.Icc 0 1) := by
  apply continuousOn_const.div (continuousOn_const.add continuousOn_id)
  intro t ht
  change (1:ℝ)+t ≠ 0
  linarith [ht.1]

theorem negBounds {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) :
    x/2 ≤ negTail x ∧ negTail x ≤ x := by
  have int := (negContinuous.mono (Set.Icc_subset_Icc (le_refl (0:ℝ)) hx.2)).intervalIntegrable_of_Icc
    (μ:=volume) hx.1
  have left := intervalIntegral.integral_mono_on hx.1
    (intervalIntegrable_const (c:=(1/2:ℝ))) int (by
      intro t ht
      apply (div_le_div_iff₀ (by norm_num) (by linarith [ht.1] : 0 < 1+t)).mpr
      linarith [ht.2,hx.2])
  have right := intervalIntegral.integral_mono_on hx.1 int
    (intervalIntegrable_const (c:=(1:ℝ))) (by
      intro t ht
      exact div_le_self zero_le_one (by linarith [ht.1]))
  unfold negTail
  rw [intervalIntegral.integral_const,smul_eq_mul] at left right
  constructor <;> linarith

theorem ratioBounds {t : ℝ} (ht : t∈Set.Ioc (0:ℝ) 1) :
    1/2 ≤ ratioTail t ∧ ratioTail t ≤ 1 := by
  obtain ⟨l,u⟩ := negBounds (Set.Ioc_subset_Icc_self ht)
  rw [ratioTail,one_div t,inv_mul_eq_div]
  exact ⟨(le_div_iff₀ ht.1).mpr (by linarith),(div_le_iff₀ ht.1).mpr (by linarith)⟩

theorem ratioInt : IntervalIntegrable ratioTail volume 0 1 := by
  have first : ContinuousOn negTail (Set.Icc 0 1) :=
    primitive zero_le_one (negContinuous.intervalIntegrable_of_Icc zero_le_one)
  have cq : ContinuousOn ratioTail (Set.Ioc 0 1) :=
    (show ContinuousOn (fun t : ℝ => 1/t) (Set.Ioc 0 1) from
      continuousOn_const.div continuousOn_id (fun t (ht : t∈Set.Ioc (0:ℝ) 1) => ht.1.ne')).mul
        (first.mono Set.Ioc_subset_Icc_self)
  apply (intervalIntegrable_const (μ:=volume) (a:=0) (b:=1) (c:=(1:ℝ))).mono_fun
  · rw [Set.uIoc_of_le zero_le_one]
    exact cq.aestronglyMeasurable measurableSet_Ioc
  · rw [Set.uIoc_of_le zero_le_one]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨l,u⟩ := ratioBounds ht
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ ratioTail t),norm_one]
    exact u

theorem doubleLower {x : ℝ} (hx : x∈Set.Icc (0:ℝ) 1) : x/2 ≤ doubleTail x := by
  have int : IntervalIntegrable ratioTail volume 0 x := by
    apply ratioInt.mono_set
    rw [Set.uIcc_of_le hx.1,Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl hx.2
  have le := intervalIntegral.integral_mono_on_of_le_Ioo hx.1
    (intervalIntegrable_const (c:=(1/2:ℝ))) int
    (fun t ht => (ratioBounds (t:=t) ⟨ht.1,ht.2.le.trans hx.2⟩).1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at le
  unfold doubleTail
  linarith

theorem shiftedCont : ContinuousOn (fun t : ℝ => 1/(2-t)) (Set.Icc 0 1) := by
  apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
  intro t ht
  change (2:ℝ)-t ≠ 0
  linarith [ht.2]

theorem positiveTerm : 0 < ∫ t in (0:ℝ)..1, 1/(2-t)*doubleTail t := by
  apply intervalIntegral.integral_pos zero_lt_one
    (shiftedCont.mul (show ContinuousOn doubleTail (Set.Icc 0 1) from primitive zero_le_one ratioInt))
  · intro t ht
    have := doubleLower (Set.Ioc_subset_Icc_self ht)
    exact mul_nonneg (div_nonneg zero_le_one (by linarith [ht.2])) (by linarith [ht.1])
  · have e : (1:ℝ)∈Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    exact ⟨1,e,mul_pos (by norm_num) (by linarith [doubleLower e])⟩

theorem tailIdentity (x : ℝ) : H [1,0] x=firstTail x := by
  norm_num [H,Hf,firstTail,tailKernel]
theorem wordIdentity (x : ℝ) :
    H [3,1,0] x=∫ t in (0:ℝ)..x, 1/(3-t)*firstTail t := by
  rw [H]
  norm_num [Hf,tailIdentity]
theorem shiftIdentity : H [2] 1=∫ t in (0:ℝ)..1, 1/(2-t) := by
  norm_num [H,Hf]
theorem signIdentity : 0 < H [2,0,-1] 1 := by
  have neg : H [-1]=negTail := by
    funext t
    norm_num [H,Hf,negTail]
  have two : H [0,-1]=doubleTail := by
    funext t
    rw [H]
    norm_num [Hf,neg,doubleTail,ratioTail]
  rw [H]
  norm_num [Hf,two]
  simpa only [one_div] using positiveTerm

theorem prefixComparison : H [3,1,0] 2 ≤ H [3,1,0] 1 + H [2] 1*H [1,0] 1 := by
  have outer : ContinuousOn (fun t : ℝ => 1/(3-t)) (Set.Icc 0 2) := by
    apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    intro t ht
    change (3:ℝ)-t ≠ 0
    linarith [ht.2]
  have all : ContinuousOn (fun t : ℝ => 1/(3-t)*firstTail t) (Set.Icc 0 2) :=
    outer.mul (primitive (by norm_num) kernelInt)
  have left := (all.mono (Set.Icc_subset_Icc (le_refl (0:ℝ)) (by norm_num : (1:ℝ) ≤ 2))).intervalIntegrable_of_Icc
    (μ:=volume) zero_le_one
  have right := (all.mono (Set.Icc_subset_Icc zero_le_one (le_refl (2:ℝ)))).intervalIntegrable_of_Icc
    (μ:=volume) (by norm_num)
  have shifted : (∫ t in (0:ℝ)..1, 1/(2-t)) = (∫ t in (1:ℝ)..2, 1/(3-t)) := by
    have eq := intervalIntegral.integral_comp_add_right (a:=0) (b:=1)
      (fun t : ℝ => 1/(3-t)) 1
    rw [zero_add,one_add_one_eq_two] at eq
    simpa only [show ∀ t : ℝ, 3-(t+1)=2-t by intro t;ring] using eq
  rw [wordIdentity,wordIdentity,shiftIdentity,tailIdentity,
    ←intervalIntegral.integral_add_adjacent_intervals left right,shifted,
    ←intervalIntegral.integral_mul_const]
  apply add_le_add le_rfl
  have c := (outer.mono (Set.Icc_subset_Icc zero_le_one (le_refl (2:ℝ)))).mul
    (continuousOn_const (c:=firstTail 1))
  apply intervalIntegral.integral_mono_on (by norm_num) right
    (c.intervalIntegrable_of_Icc (by norm_num))
  intro t ht
  exact mul_le_mul_of_nonneg_left (tailDecreases t ht)
    (div_nonneg zero_le_one (by linarith [ht.2]))

-- The factor H(2,0)(1) multiplied by H(0)(1)=0 also has a
-- convergent integral, since the second denominator stays ≥ 1.
theorem finiteMixedTerm : IntervalIntegrable (fun t => 1/(2-t)*Real.log t) volume 0 1 := by
  have h : ContinuousOn (fun t : ℝ => 1/(2-t)) [[(0:ℝ),1]] := by
    rw [Set.uIcc_of_le zero_le_one];exact shiftedCont
  simpa only [mul_comm] using (intervalIntegral.intervalIntegrable_log'.mul_continuousOn h)

theorem refute_claim_11 : ¬ Audit.A7056.claim_11 := by
  intro h
  have ok : HDefined ([3]++[1,0]) (1+1) := by
    refine ⟨by norm_num,Or.inr (Or.inr ⟨[3],[0],rfl,by simp,?_⟩)⟩
    norm_num [q]
  have eq := (h [3] [0] 1 1 (by simp) zero_lt_one (by simp)
    (by norm_num) (by norm_num) ok).2 le_rfl
  have zero : H [0] 1=0 := by norm_num [H]
  norm_num [zero] at eq
  linarith only [eq,prefixComparison,signIdentity]

end Sub.S8281
