import Audit.A10234
import Audit.A10234s2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10756

open MeasureTheory Real Finset
open Audit.A10234 Audit.A10234s2
variable {p q n : ℕ}
private theorem local_mean (a : Tab n) :
    mean2 a = (1 / (n:ℝ)^2) * ∑ i, ∑ j, a i j := by
  unfold mean2 avg
  rw [← Finset.sum_div]
  simp only [div_eq_mul_inv]
  ring
private theorem center_eq (X : Fin n → Vec p) (i j : Fin n) :
    dc (distTab X) i j = centeredDistance X i j := by
  rw [dc,local_mean]
  simp only [avg, distTab,dist_eq_norm,centeredDistance,sampleDistance,rowMean,colMean,grandMean,
    div_eq_mul_inv,one_mul]
  ring
private theorem emp_agree (X : Fin n → Vec p) (Y : Fin n → Vec q) :
    empiricalDistanceCovarianceSq X Y = emp (distTab X) (distTab Y) := by
  simp only [emp,rawProd, local_mean,center_eq,empiricalDistanceCovarianceSq]
private theorem xi_agree (X : Fin n → Vec p) (Y : Fin n → Vec q) (t : Vec p) (s : Vec q) :
    empiricalCharDiff X Y t s = eXi X Y (t,s) := by
  simp only [empiricalCharDiff,empiricalCharJoint,empiricalCharX,empiricalCharY,charExp,
    eXi,ca,ph,real_inner_comm t,real_inner_comm s,Complex.ofReal_add,mul_add,Complex.exp_add,
    div_eq_mul_inv]
  ring
private theorem weight_agree (X : Fin n → Vec p) (Y : Fin n → Vec q) :
    weightedNormSq p q (fun t s => empiricalCharDiff X Y t s) =
       ∫ t, ∫ s, epower X Y (t,s) := by
  have hp (d : ℕ) (a : Vec d) : invK a = 1 / ‖a‖ ^ (d + 1) := by
    rw [invK,← Real.rpow_natCast ‖a‖ (d+1),Nat.cast_add,Nat.cast_one]
  unfold weightedNormSq
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with s
  rw [distWeight,xi_agree, epower,hp,hp]
  simp only [cConst,cd,div_eq_mul_inv,mul_inv,one_mul]
  ring

private theorem link_avg_add (f g : Fin n → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp [avg, Finset.sum_add_distrib, add_div]
private theorem link_avg_sub (f g : Fin n → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  simp [avg, Finset.sum_sub_distrib, sub_div]
private theorem link_avg_left (b : ℝ) (f : Fin n → ℝ) :
    avg (fun i => b * f i) = b * avg f := by
  rw [avg, ← Finset.mul_sum, avg, mul_div_assoc]
private theorem link_avg_right (f : Fin n → ℝ) (b : ℝ) :
    avg (fun i => f i * b) = avg f * b := by
  rw [avg, ← Finset.sum_mul, avg, div_mul_eq_mul_div]
private theorem link_avg_const (hn : 0 < n) (b : ℝ) : avg (fun _ : Fin n => b) = b := by
  simp [avg]
  field_simp
private theorem link_avg_swap (a : Tab n) :
    avg (fun i => avg (a i)) = avg (fun j => avg fun i => a i j) := by
  simp only [avg, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem link_dc_row (hn : 0 < n) (a : Tab n) (i : Fin n) :
    avg (dc a i) = 0 := by
  unfold dc mean2
  rw [link_avg_add, link_avg_sub, link_avg_sub, link_avg_const hn, link_avg_const hn, ← link_avg_swap]
  ring

private theorem link_dc_col (hn : 0 < n) (a : Tab n) (j : Fin n) :
    avg (fun i => dc a i j) = 0 := by
  unfold dc mean2
  rw [link_avg_add, link_avg_sub, link_avg_sub, link_avg_const hn, link_avg_const hn]
  ring

private theorem link_emp_reduce (hn : 0 < n) (a b : Tab n) :
    emp a b = rawProd a (dc b) := by
  let c := dc b
  unfold emp rawProd mean2
  change avg (fun i => avg (fun j => dc a i j * c i j)) =
    avg (fun i => avg (fun j => a i j * c i j))
  have h : ∀ i, avg (fun j => dc a i j * c i j) =
      avg (fun j => a i j * c i j) - avg (fun j => avg (fun k => a k j) * c i j) := by
    intro i
    simp only [dc, add_mul, sub_mul, link_avg_add, link_avg_sub, link_avg_left]
    simp only [show avg (fun j => c i j) = 0 from link_dc_row hn b i]
    ring
  simp_rw [h]
  rw [link_avg_sub, link_avg_swap (fun i j => avg (fun k => a k j) * c i j)]
  simp only [link_avg_left, show ∀ j, avg (fun i => c i j) = 0 from link_dc_col hn b, mul_zero]
  simp [avg]

private theorem link_third_eq (a b : Tab n) :
    thirdS a b = avg (fun i => avg (a i) * avg (b i)) := by
  simp only [thirdS, avg, ← Finset.mul_sum, ← Finset.sum_mul, div_mul_div_comm,
    ← Finset.sum_div, div_div, pow_succ, pow_zero, one_mul]


private theorem link_emp_eq (hn : 0 < n) (a b : Tab n)
    (ha : ∀ i j, a i j = a j i) (hb : ∀ i j, b i j = b j i) :
    emp a b = firstS a b + secondS a b - 2 * thirdS a b := by
  rw [link_emp_reduce hn, link_third_eq]
  have cols : avg (fun i => avg (fun j => a i j * avg (fun k => b k j))) =
      avg (fun i => avg (a i) * avg (b i)) := by
    rw [link_avg_swap (fun i j => a i j * avg (fun k => b k j))]
    congr 1
    funext j
    rw [link_avg_right]
    rw [show (fun i => a i j) = a j from funext (fun i => ha i j),
      show (fun i => b i j) = b j from funext (fun i => hb i j)]
  unfold firstS secondS rawProd mean2
  simp only [dc, mul_add, mul_sub, link_avg_add, link_avg_sub, link_avg_right, cols, mean2]
  ring



private noncomputable def pairEnergy (x y t : Vec p) :=
  ‖ph x t - ph y t‖ ^ 2 * invK t
private theorem two_nonzero (x y : Vec p) (h : x ≠ y) :
    emp (distTab ![x,y]) (distTab ![x,y]) ≠ 0 := by
  have hpos := dist_pos.mpr h
  rw [link_emp_eq (by decide) (distTab ![x,y]) (distTab ![x,y]) (fun i j => dist_comm _ _) (fun i j => dist_comm _ _)]
  simp [firstS,secondS,thirdS,rawProd,mean2,avg,Fin.sum_univ_succ,distTab,dist_comm y x]
  nlinarith [sq_pos_of_pos hpos]
private theorem two_energy (x y t s : Vec p) :
    epower ![x,y] ![x,y] (t,s) =
      ((pairEnergy x y t / 16) / (cd p * cd p)) * pairEnergy x y s := by
  have hx : eXi ![x,y] ![x,y] (t,s) =
      (ph x t - ph y t) * (ph x s - ph y s) / 4 := by
    norm_num [eXi, ca, Fin.sum_univ_succ]
    ring
  rw [epower,hx,norm_div,norm_mul]
  norm_num [pairEnergy,div_eq_mul_inv]
  ring

private theorem energy_integrable (h : Audit.A10234s2.claim_1)
    (hp : 0 < p) (x y : Vec p) : Integrable (pairEnergy x y) := by
  by_cases he : x = y
  · subst y
    simp [show pairEnergy x x = 0 by funext t; simp [pairEnergy]]
  by_contra hn
  have z := h p p 2 hp hp (by decide) ![x,y] ![x,y]
  rw [emp_agree,weight_agree] at z
  simp_rw [two_energy, integral_const_mul, integral_undef hn, mul_zero, integral_zero] at z
  exact two_nonzero x y he z

private noncomputable def δP (X : Fin n → Vec p) (Y : Fin n → Vec q)
    (z : Vec p × Vec q) (ij : Fin n × Fin n) :=
  (ph (X ij.1) z.1 - ph (X ij.2) z.1) * (ph (Y ij.1) z.2 - ph (Y ij.2) z.2)
private theorem swap_prod (f g : Fin n → ℂ) :
    ∑ i, ∑ j, (f i - f j) * (g i - g j) =
      2*(n:ℂ)*(∑ i, f i*g i) - 2*(∑ i, f i)*(∑ i, g i) := by
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring
private theorem xi_expansion (hn : 0 < n) (X : Fin n → Vec p) (Y : Fin n → Vec q)
    (z : Vec p × Vec q) : eXi X Y z =
    (2 * (n:ℂ)^2)⁻¹ * ∑ ij : Fin n × Fin n, δP X Y z ij := by
  rw [Fintype.sum_prod_type]
  unfold δP
  rw [swap_prod (fun i => ph (X i) z.1) (fun i => ph (Y i) z.2)]
  unfold eXi ca
  have hh : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  field_simp

private theorem cd_pos' (a : ℕ) : 0 < cd a := by
  unfold cd
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))
private theorem inv_nonneg' (t : Vec p) : 0 ≤ invK t := by unfold invK; positivity
private theorem e_nonneg (X : Fin n → Vec p) (Y : Fin n → Vec q) (z : Vec p × Vec q) :
    0 ≤ epower X Y z :=
  div_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg' _) (inv_nonneg' _)))
    (mul_pos (cd_pos' p) (cd_pos' q)).le
private theorem e_meas (X : Fin n → Vec p) (Y : Fin n → Vec q) :
    Measurable (epower X Y) := by
  unfold epower eXi ca ph invK
  fun_prop

private theorem from_pairs (h : Audit.A10234s2.claim_1)
    (hp : 0 < p) (hq : 0 < q) (hn : 0 < n)
    (X : Fin n → Vec p) (Y : Fin n → Vec q) :
    Integrable (epower X Y) (volume.prod volume) := by
  let D := (2 * (n:ℂ)^2)⁻¹
  let N : ℝ := (Finset.univ : Finset (Fin n × Fin n)).card
  let C := ‖D‖^2 * N / (cd p * cd q)
  let L := fun (ij : Fin n × Fin n) (z : Vec p × Vec q) =>
    pairEnergy (X ij.1) (X ij.2) z.1 * pairEnergy (Y ij.1) (Y ij.2) z.2
  have hi (ij : Fin n × Fin n) : Integrable (L ij) (volume.prod volume) :=
    (energy_integrable h hp _ _).mul_prod (energy_integrable h hq _ _)
  have hi' : Integrable (fun z => ∑ ij, L ij z) (volume.prod volume) :=
    integrable_finsetSum _ (fun ij _ => hi ij)
  apply (hi'.const_mul C).mono' (e_meas _ _).aestronglyMeasurable
  filter_upwards with z
  have hb : ‖∑ ij, δP X Y z ij‖ ^ 2 ≤ N * ∑ ij, ‖δP X Y z ij‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (sq_sum_le_card_mul_sum_sq (f:=fun ij => ‖δP X Y z ij‖))
  have he : (∑ ij, L ij z) = (∑ ij, ‖δP X Y z ij‖^2) * (invK z.1 * invK z.2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij _
    simp only [L,pairEnergy,δP,norm_mul,mul_pow]
    ring
  rw [Real.norm_eq_abs,abs_of_nonneg (e_nonneg X Y z),epower,xi_expansion hn,norm_mul,mul_pow,he]
  have hle := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (sq_nonneg ‖D‖))
       (mul_nonneg (inv_nonneg' z.1) (inv_nonneg' z.2)))
    (mul_pos (cd_pos' p) (cd_pos' q)).le
  apply hle.trans_eq
  unfold C
  ring

theorem solution : Audit.A10234.claim_2 ↔ Audit.A10234s2.claim_1 := by
  constructor
  · intro h p q n hp hq hn X Y
    obtain ⟨hi,_,he,_⟩ := h p q n hp hq hn X Y
    rw [emp_agree,weight_agree,←integral_prod (epower X Y) hi]
    exact he
  · intro h p q n hp hq hn X Y
    have hi := from_pairs h hp hq hn X Y
    have he := h p q n hp hq hn X Y
    rw [emp_agree,weight_agree, ← integral_prod (epower X Y) hi] at he
    refine ⟨hi,?_,he,?_⟩
    · rw [he]
      exact integral_nonneg (e_nonneg _ _)
    · unfold empiricalNorm
      rw [← he]
      exact link_emp_eq hn _ _ (fun i j => dist_comm _ _) (fun i j => dist_comm _ _)

end Sub.S10756
