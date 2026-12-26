import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9837

open Filter MeasureTheory Set Real
open scoped Topology Real BigOperators

def positiveGrid {m n : ℕ} (L : Fin m → Fin n → ℝ) : Prop := ∀ i j, 0 < L i j

noncomputable def rowMass {m n : ℕ} (L : Fin m → Fin n → ℝ) (i : Fin m) := ∑ j, L i j

noncomputable def colMass {m n : ℕ} (L : Fin m → Fin n → ℝ) (j : Fin n) := ∑ i, L i j

noncomputable def totalMass {m n : ℕ} (L : Fin m → Fin n → ℝ) := ∑ i, ∑ j, L i j

noncomputable def balance {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (f : ℝ → ℝ) :=
  (∑ i, f (rowMass L i)) + (∑ j, f (colMass L j)) - ρ * ∑ i, ∑ j, f (L i j)

theorem row_pos {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    (i : Fin m) : 0 < rowMass L i := Finset.sum_pos (fun j _ => h i j) Finset.univ_nonempty

theorem col_pos {m n : ℕ} [NeZero m] {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    (j : Fin n) : 0 < colMass L j := Finset.sum_pos (fun i _ => h i j) Finset.univ_nonempty

noncomputable def bh (x : ℝ) := 1 / (exp x - 1)

noncomputable def ih (x : ℝ) := if x = 0 then 0 else bh (1 / x)

noncomputable def br (x : ℝ) := exp (1 / x) * (1 - 2*x) + 2*x + 1

noncomputable def br1 (x : ℝ) := 2 - exp (1 / x) * (1 / x^2 - 2 / x + 2)

noncomputable def ih1 (x : ℝ) := exp (1 / x) / ((exp (1 / x) - 1)^2 * x^2)

noncomputable def ih2 (x : ℝ) := exp (1 / x) * br x / ((exp (1 / x) - 1)^3 * x^4)

noncomputable def kern {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ u : ℝ) :=
  balance L ρ (fun a => bh (u/a))

theorem exp_minus_pos {x : ℝ} (hx : 0 < x) : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)

theorem bh_pos {x : ℝ} (hx : 0 < x) : 0 < bh x := one_div_pos.mpr (exp_minus_pos hx)

theorem ih_at_zero : ih 0 = 0 := by simp [ih]

theorem ih_pos_eq {x : ℝ} (hx : 0 < x) : ih x = bh (1 / x) := by simp [ih,hx.ne']

theorem exp_recip_deriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun u : ℝ => exp (1/u)) (-(exp (1/x) / x^2)) x := by
  convert (((hasDerivAt_const x (1 : ℝ)).div (hasDerivAt_id' x) hx.ne').exp) using 1
  simp only [Pi.div_apply]
  ring

theorem hasDbr {x : ℝ} (hx : 0 < x) : HasDerivAt br (br1 x) x := by
  have h2 := (hasDerivAt_id' x).const_mul (2 : ℝ)
  convert (((exp_recip_deriv hx).mul (h2.const_sub 1)).add h2).add_const 1 using 1 <;> try rfl
  unfold br1
  field_simp
  ring

theorem hasDbr1 {x : ℝ} (hx : 0 < x) : HasDerivAt br1 (exp (1/x) / x^4) x := by
  have h := hasDerivAt_id' x
  have h2 := (((hasDerivAt_const x (1 : ℝ)).div (h.pow 2) (pow_ne_zero _ hx.ne')).sub
    ((hasDerivAt_const x (2 : ℝ)).div h hx.ne')).add_const 2
  convert ((exp_recip_deriv hx).mul h2).const_sub 2 using 1 <;> try rfl
  simp only [Pi.div_apply,Pi.pow_apply,Pi.sub_apply]
  field_simp
  ring

theorem hasDih {x : ℝ} (hx : 0 < x) : HasDerivAt ih (ih1 x) x := by
  have he := exp_minus_pos (one_div_pos.mpr hx)
  have hd : HasDerivAt (fun t : ℝ => bh (1/t)) (ih1 x) x := by
    convert ((hasDerivAt_const x (1 : ℝ)).div ((exp_recip_deriv hx).sub_const 1) he.ne') using 1 <;> try rfl
    unfold ih1
    field_simp
    ring
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx] with t ht using ih_pos_eq ht

theorem hasDih1 {x : ℝ} (hx : 0 < x) : HasDerivAt ih1 (ih2 x) x := by
  have h := exp_recip_deriv hx
  have he := exp_minus_pos (one_div_pos.mpr hx)
  convert h.div (((h.sub_const 1).pow 2).mul ((hasDerivAt_id' x).pow 2)) (mul_ne_zero (pow_ne_zero 2 he.ne') (pow_ne_zero 2 hx.ne')) using 1 <;> try rfl
  unfold ih2 br
  simp only [Pi.mul_apply,Pi.pow_apply]
  field_simp
  ring

theorem ih_zero_limit : Tendsto ih (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => exp x⁻¹) (𝓝[>] 0) atTop :=
    Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
  have hl : Tendsto (fun t : ℝ => bh (1/t)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [bh,one_div,sub_eq_add_neg,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) h)
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (ih_pos_eq ht).symm

theorem br_limit : Tendsto br atTop (𝓝 0) := by
  have hs := ((Real.hasDerivAt_exp 0).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)).comp
    tendsto_inv_atTop_nhdsGT_zero
  have he : Tendsto (fun x : ℝ => exp x⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (Real.continuous_exp.tendsto 0).comp tendsto_inv_atTop_zero
  simp only [Function.comp_def,zero_add,exp_zero,inv_inv,smul_eq_mul] at hs
  have hh := (he.add_const 1).sub (hs.const_mul 2)
  rw [show (1 : ℝ)+1-2*1 = 0 by norm_num] at hh
  refine hh.congr' (Eventually.of_forall fun x => ?_)
  simp only [br,one_div]
  ring

theorem br1_limit : Tendsto br1 atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have he := hi.rexp
  have hh := (he.mul (((hi.pow 2).sub (hi.const_mul 2)).add_const 2)).const_sub 2
  unfold br1
  simpa only [div_eq_mul_inv,one_mul,← inv_pow,exp_zero,zero_pow (by decide : 2 ≠ 0),
    mul_zero,sub_zero,zero_add,sub_self] using hh

theorem mono_limit_lt {f : ℝ → ℝ} {c : ℝ} (hm : StrictMonoOn f (Ioi 0))
    (hl : Tendsto f atTop (𝓝 c)) {x : ℝ} (hx : 0 < x) : f x < c := by
  have h : f (x+1) ≤ c := by
    apply ge_of_tendsto hl
    filter_upwards [eventually_gt_atTop (x+1)] with t ht
    exact (hm (show x+1 ∈ Ioi (0 : ℝ) from by simp;linarith)
      (show t ∈ Ioi (0 : ℝ) from by simp;linarith) ht).le
  exact lt_of_lt_of_le (hm hx (show 0 < x+1 by linarith) (lt_add_one x)) h

theorem anti_limit_gt {f : ℝ → ℝ} {c : ℝ} (hm : StrictAntiOn f (Ioi 0))
    (hl : Tendsto f atTop (𝓝 c)) {x : ℝ} (hx : 0 < x) : c < f x := by
  have h : c ≤ f (x+1) := by
    apply le_of_tendsto hl
    filter_upwards [eventually_gt_atTop (x+1)] with t ht
    exact (hm (show 0 < x+1 by linarith) (show 0 < t by linarith) ht).le
  exact lt_of_le_of_lt h (hm hx (show 0 < x+1 by linarith) (lt_add_one x))

theorem br_pos {x : ℝ} (hx : 0 < x) : 0 < br x := by
  have hm : StrictMonoOn br1 (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun t ht => (hasDbr1 ht).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(hasDbr1 ht).deriv]
    exact div_pos (exp_pos _) (pow_pos ht _)
  have ha : StrictAntiOn br (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun t ht => (hasDbr ht).continuousAt.continuousWithinAt)
    rw [isOpen_Ioi.interior_eq]
    intro t ht
    rw [(hasDbr ht).deriv]
    exact mono_limit_lt hm br1_limit ht
  exact anti_limit_gt ha br_limit hx

theorem ih_cont : ContinuousOn ih (Ici 0) := by
  intro x hx
  rcases (mem_Ici.mp hx).eq_or_lt with he|h
  · subst x
    rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,ih_at_zero]
    exact ih_zero_limit
  exact (hasDih h).continuousAt.continuousWithinAt

theorem ih_second {x : ℝ} (hx : 0 < x) : deriv (deriv ih) x = ih2 x := by
  have he : deriv ih =ᶠ[𝓝 x] ih1 := by
    filter_upwards [eventually_gt_nhds hx] with t ht using (hasDih ht).deriv
  exact he.deriv_eq.trans (hasDih1 hx).deriv

theorem ih_convex : StrictConvexOn ℝ (Ici 0) ih := by
  apply strictConvexOn_of_deriv2_pos (convex_Ici _) ih_cont
  rw [interior_Ici]
  intro x hx
  change 0 < deriv (deriv ih) x
  rw [ih_second hx,ih2]
  exact div_pos (mul_pos (exp_pos _) (br_pos hx))
    (mul_pos (pow_pos (exp_minus_pos (one_div_pos.mpr hx)) _) (pow_pos hx _))

theorem bh_avg_lt {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a < b) :
    bh (x/a) < a * (bh (x/b) / b) := by
  have hb := ha.trans hab
  have hap := div_pos ha hx
  have hbp := div_pos hb hx
  have h := ih_convex.secant_strict_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hap.le)
    (mem_Ici.mpr hbp.le) hap.ne' hbp.ne' (div_lt_div_of_pos_right hab hx)
  rw [ih_at_zero,sub_zero,sub_zero,sub_zero,sub_zero,ih_pos_eq hap,ih_pos_eq hbp,one_div,one_div,inv_div,inv_div] at h
  field_simp at h ⊢
  linarith

theorem bh_avg_le {x a b : ℝ} (hx : 0 < x) (ha : 0 < a) (hab : a ≤ b) :
    bh (x/a) ≤ a * (bh (x/b) / b) := by
  rcases hab.eq_or_lt with rfl|h
  · rw [mul_div_cancel₀ _ ha.ne']
  exact (bh_avg_lt hx ha h).le

theorem bh_sum {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {x : ℝ} (hx : 0 < x) :
    (∑ i, bh (x/a i)) ≤ bh (x / (∑ i, a i)) := by
  have hp := Finset.sum_pos (s := Finset.univ) (f := a) (fun i _ => ha i) Finset.univ_nonempty
  refine (Finset.sum_le_sum (fun i _ => bh_avg_le hx (ha i)
    (Finset.single_le_sum (s := Finset.univ) (f := a) (fun i _ => (ha i).le)
      (Finset.mem_univ i)))).trans_eq ?_
  rw [← Finset.sum_mul,mul_div_cancel₀ _ hp.ne']

noncomputable def allTerms {m n : ℕ} (L : Fin m → Fin n → ℝ) (u : ℝ) :=
  ∑ i, ∑ j, bh (u / L i j)

theorem terms_pos {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {u : ℝ} (hu : 0 < u) : 0 < allTerms L u :=
  Finset.sum_pos (fun i _ => Finset.sum_pos
    (fun j _ => bh_pos (div_pos hu (h i j))) Finset.univ_nonempty) Finset.univ_nonempty

theorem rows_ge {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    {u : ℝ} (hu : 0 < u) : allTerms L u ≤ ∑ i, bh (u / rowMass L i) :=
  Finset.sum_le_sum fun i _ => bh_sum (h i) hu

theorem cols_ge {m n : ℕ} [NeZero m] {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    {u : ℝ} (hu : 0 < u) : allTerms L u ≤ ∑ j, bh (u / colMass L j) := by
  rw [allTerms,Finset.sum_comm]
  exact Finset.sum_le_sum fun j _ => bh_sum (fun i => h i j) hu

theorem kern_ge {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ u : ℝ} (hr : ρ ≤ 2) (hu : 0 < u) : 0 ≤ kern L ρ u := by
  change 0 ≤ (∑ i, bh (u / rowMass L i)) + (∑ j, bh (u / colMass L j)) - ρ * allTerms L u
  linarith [rows_ge h hu,cols_ge h hu,mul_le_mul_of_nonneg_right hr (terms_pos h hu).le]

noncomputable def lg (x : ℝ) := log (Gamma x)

noncomputable def psiR := deriv lg

theorem lg_succ {x : ℝ} (hx : 0 < x) : lg (x+1) = lg x + log x := by
  rw [lg,lg,Gamma_add_one hx.ne',log_mul hx.ne' (Gamma_pos_of_pos hx).ne',add_comm]

theorem hasD_lg {x : ℝ} (hx : 0 < x) : HasDerivAt lg (psiR x) x :=
  (((Real.differentiableAt_Gamma (s := x) fun _ => ne_of_gt (by linarith)).log
    (Gamma_pos_of_pos hx).ne')).hasDerivAt

theorem psiR_succ {x : ℝ} (hx : 0 < x) : psiR (x+1) = psiR x + 1/x := by
  have he : (fun t => lg (t+1)) =ᶠ[𝓝 x] lg + log := by
    filter_upwards [eventually_gt_nhds hx] with t ht using lg_succ ht
  have h := (hasD_lg hx).add (Real.hasDerivAt_log hx.ne')
  rw [psiR,← deriv_comp_add_const,he.deriv_eq,h.deriv,one_div]
  rfl

theorem psiR_one : psiR 1 = -eulerMascheroniConstant := by
  have hg := Real.differentiableAt_Gamma (s := 1) (fun m => ne_of_gt (by linarith))
  rw [psiR,show lg = (fun t => log (Gamma t)) from rfl,deriv.log hg (by simp),Gamma_one,
    div_one,eulerMascheroniConstant_eq_neg_deriv,neg_neg]

theorem psiR_sandwich {x : ℝ} (hx : 0 < x) :
    log x ≤ psiR (x+1) ∧ psiR (x+1) ≤ log (x+1) := by
  have hc : ConvexOn ℝ (Ioi 0) lg := Real.convexOn_log_Gamma
  have hd := (hasD_lg (by positivity : 0 < x+1)).differentiableAt
  have hlo := hc.slope_le_deriv (mem_Ioi.mpr hx) (mem_Ioi.mpr (by positivity : 0 < x+1))
    (by linarith) hd
  have hhi := hc.deriv_le_slope (mem_Ioi.mpr (by positivity : 0 < x+1))
    (mem_Ioi.mpr (by positivity : 0 < x+1+1)) (by linarith) hd
  rw [slope_def_field,lg_succ hx,add_sub_cancel_left,add_sub_cancel_left,div_one] at hlo
  rw [slope_def_field,lg_succ (by positivity : 0 < x+1),add_sub_cancel_left,
    add_sub_cancel_left,div_one] at hhi
  exact ⟨hlo,hhi⟩

theorem log_shift_limit (a : ℝ) :
    Tendsto (fun t : ℝ => log (t+a) - log t) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => 1+a*t⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero.const_mul a).const_add 1
  have hl := he.log one_ne_zero
  rw [log_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),eventually_gt_atTop (-a)] with t ht hta
  rw [← log_div (by linarith) ht.ne',add_div,div_self ht.ne',div_eq_mul_inv]

theorem psi_asymp : Tendsto (fun t : ℝ => psiR (t+1) - log t) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (log_shift_limit 1)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    exact sub_nonneg.mpr (psiR_sandwich ht).1
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact sub_le_sub (psiR_sandwich ht).2 le_rfl

theorem psi_shift_limit (a : ℝ) :
    Tendsto (fun t : ℝ => psiR ((t+a)+1) - log t) atTop (𝓝 0) := by
  have hh := (psi_asymp.comp (tendsto_atTop_add_const_right atTop a tendsto_id)).add
    (log_shift_limit a)
  simpa only [Function.comp_def,id_eq,sub_add_sub_cancel,zero_add] using hh

theorem psi_sum_eq {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((1 : ℝ) / (k+1:ℝ) - 1 / ((k:ℝ)+1+x)) =
    psiR (1+x) - psiR 1 + (psiR ((N:ℝ)+1) - psiR (((N:ℝ)+x)+1)) := by
  induction N with
  | zero => simp;rw [add_comm x 1];ring
  | succ n ih =>
    have h1 := psiR_succ (show 0 < (n:ℝ)+1 by positivity)
    have h2 := psiR_succ (show 0 < (n:ℝ)+x+1 by positivity)
    rw [Finset.sum_range_succ,ih,Nat.cast_succ,show (n:ℝ)+1+x = n+x+1 by ring,h1,h2]
    ring

theorem psi_hasSum {x : ℝ} (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (1 : ℝ) / (k+1:ℝ) - 1 / ((k:ℝ)+1+x)) (psiR (1+x) - psiR 1) := by
  have hn : ∀ k : ℕ, 0 ≤ (1 : ℝ) / (k+1:ℝ) - 1 / ((k:ℝ)+1+x) :=
    fun k => sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right hx))
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  have h := ((psi_asymp.sub (psi_shift_limit x)).comp tendsto_natCast_atTop_atTop).const_add
    (psiR (1+x) - psiR 1)
  simp only [sub_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_def,psi_sum_eq hx]
  ring

noncomputable def rate (a : ℝ) (k : ℕ) := ((k:ℝ)+1)/a

noncomputable def bellTerm (a : ℝ) (k : ℕ) (u : ℝ) := exp (-rate a k * u)

noncomputable def jump (t u : ℝ) := 1 - exp (-t * u)

theorem rate_pos {a : ℝ} (ha : 0 < a) (k : ℕ) : 0 < rate a k := by
  unfold rate;positivity

theorem bell_sum {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasSum (fun k : ℕ => bellTerm a k u) (bh (u/a)) := by
  have h := div_pos hu ha
  have he := (hasSum_geometric_of_lt_one (exp_pos (-(u/a))).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h))).mul_right (exp (-(u/a)))
  have hh : (1 - exp (-(u/a)))⁻¹ * exp (-(u/a)) = bh (u/a) := by
    rw [bh,exp_neg]
    have hp := exp_pos (u/a)
    have hp' := exp_minus_pos h
    have hx : 1 - (exp (u/a))⁻¹ = (exp (u/a) - 1) / exp (u/a) := by field_simp
    rw [hx,inv_div]
    field_simp
  rw [hh] at he
  apply he.congr_fun
  intro k
  rw [bellTerm,rate,← Real.exp_nat_mul,← exp_add]
  congr 1
  ring

theorem integral_of_pos_series {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {v : ℝ}
    (hi : ∀ k, IntegrableOn (F k) (Ioi 0)) (hp : ∀ k u, 0 < u → 0 ≤ F k u)
    (hs : ∀ u, 0 < u → HasSum (fun k => F k u) (g u))
    (hv : HasSum (fun k => ∫ u in Ioi (0:ℝ), F k u) v) : (∫ u in Ioi (0:ℝ), g u) = v := by
  have hnorm : Summable (fun k => ∫ u in Ioi (0:ℝ), ‖F k u‖) := by
    apply hv.summable.congr
    intro k
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact (Real.norm_of_nonneg (hp k u hu)).symm
  refine Eq.trans ?_ ((integral_tsum_of_summable_integral_norm hi hnorm).symm.trans hv.tsum_eq)
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  exact (hs u hu).tsum_eq.symm

theorem jump_nonneg {t u : ℝ} (ht : 0 ≤ t) (hu : 0 < u) : 0 ≤ jump t u := by
  rw [jump,sub_nonneg,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hu.le

theorem jump_bound {t u : ℝ} (_ht : 0 ≤ t) (_hu : 0 < u) : jump t u ≤ t*u := by
  have h := Real.add_one_le_exp (-t*u)
  unfold jump
  linarith

theorem bell_jump {a t : ℝ} {k : ℕ} (ha : 0 < a) (ht : 0 ≤ t) :
    IntegrableOn (fun u => jump t u * bellTerm a k u) (Ioi (0:ℝ)) ∧
    (∫ u in Ioi (0:ℝ), jump t u * bellTerm a k u) =
      a * (1 / ((k:ℝ)+1) - 1 / ((k:ℝ)+1+a*t)) := by
  have h := rate_pos ha k
  have h' : 0 < rate a k + t := by linarith
  have he : (fun u => jump t u * bellTerm a k u) =
      (fun u => exp (-rate a k * u)) - (fun u => exp (-(rate a k+t)*u)) := by
    ext u
    simp only [Pi.sub_apply,jump,bellTerm,sub_mul,one_mul,← exp_add]
    congr 2
    ring
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h) 0
  have hi' := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr h') 0
  rw [he]
  refine ⟨hi.sub hi',?_⟩
  change (∫ u in Ioi (0:ℝ), exp (-rate a k * u) - exp (-(rate a k+t)*u)) = _
  rw [integral_sub hi hi']
  simp only [integral_exp_mul_Ioi (neg_lt_zero.mpr h),
    integral_exp_mul_Ioi (neg_lt_zero.mpr h'),mul_zero,exp_zero,neg_div_neg_eq]
  rw [rate]
  have hk : 0 < (k:ℝ)+1 := by positivity
  have hk' : 0 < (k:ℝ)+1+a*t := by positivity
  field_simp

theorem psi_integral {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    (∫ u in Ioi (0:ℝ), jump t u * bh (u/a)) = a * (psiR (1+a*t) - psiR 1) := by
  apply integral_of_pos_series (F := fun k u => jump t u * bellTerm a k u)
  · exact fun _ => (bell_jump ha ht).1
  · exact fun _ _ hu => mul_nonneg (jump_nonneg ht hu) (exp_pos _).le
  · exact fun u hu => (bell_sum ha hu).mul_left (jump t u)
  apply ((psi_hasSum (mul_nonneg ha.le ht)).mul_left a).congr_fun
  exact fun _ => (bell_jump ha ht).2

theorem int_u_exp {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0:ℝ), u * exp (-b * u)) = (b^2)⁻¹ := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (by norm_num) (by norm_num) hb
  rw [div_one,div_one,show (1:ℝ)+1 = 2 by norm_num,Real.rpow_neg hb.le,rpow_two,div_one,Gamma_two] at h
  simpa only [rpow_one,mul_one] using h

theorem int_moment_one {a : ℝ} (ha : 0 < a) :
    (∫ u in Ioi (0:ℝ), u * bh (u/a)) = a^2 * (π^2/6) := by
  apply integral_of_pos_series (F := fun k u => u * bellTerm a k u)
  · intro k
    apply Integrable.of_integral_ne_zero
    unfold bellTerm
    rw [int_u_exp (rate_pos ha k)]
    exact inv_ne_zero (pow_ne_zero _ (rate_pos ha k).ne')
  · exact fun _ _ hu => mul_nonneg hu.le (exp_pos _).le
  · exact fun u hu => (bell_sum ha hu).mul_left u
  have hs : HasSum (fun k : ℕ => (1:ℝ) / ((k:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  apply (hs.mul_left (a^2)).congr_fun
  intro k
  unfold bellTerm
  rw [int_u_exp (rate_pos ha k),rate,div_pow,inv_div,mul_one_div]

theorem intable_moment_one {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u => u * bh (u/a)) (Ioi (0:ℝ)) :=
  Integrable.of_integral_ne_zero (by rw [int_moment_one ha];positivity)

theorem intable_jump {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    IntegrableOn (fun u => jump t u * bh (u/a)) (Ioi (0:ℝ)) := by
  have hi := (intable_moment_one ha).const_mul t
  refine hi.mono_nonneg ?_ ?_ ?_
  · apply Measurable.aestronglyMeasurable
    unfold jump bh
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (jump_nonneg ht hu) (bh_pos (div_pos hu ha)).le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← mul_assoc t]
  exact mul_le_mul_of_nonneg_right (jump_bound ht hu) (bh_pos (div_pos hu ha)).le

theorem bal_mul {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ c : ℝ) (f : ℝ → ℝ) :
    balance L ρ (fun a => c * f a) = c * balance L ρ f := by
  simp only [balance,← Finset.mul_sum]
  ring

theorem bal_sub {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (f g : ℝ → ℝ) :
    balance L ρ (fun a => f a - g a) = balance L ρ f - balance L ρ g := by
  simp only [balance,Finset.sum_sub_distrib]
  ring

theorem bal_linear {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ c : ℝ) :
    balance L ρ (fun a => a * c) = (2-ρ) * totalMass L * c := by
  simp only [balance,rowMass,colMass,totalMass,← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => L i j)]
  ring

theorem bal_congr {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {f g : ℝ → ℝ} (he : ∀ a, 0 < a → f a = g a) :
    balance L ρ f = balance L ρ g := by
  unfold balance
  congr 2
  · exact Finset.sum_congr rfl fun i _ => he _ (row_pos h i)
  · exact Finset.sum_congr rfl fun j _ => he _ (col_pos h j)
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => he _ (h i j)

theorem bal_deriv {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {f : ℝ → ℝ → ℝ} {f' : ℝ → ℝ} {t : ℝ}
    (hf : ∀ a, 0 < a → HasDerivAt (f a) (f' a) t) :
    HasDerivAt (fun s => balance L ρ (fun a => f a s)) (balance L ρ f') t := by
  unfold balance
  exact ((HasDerivAt.fun_sum fun i _ => hf _ (row_pos h i)).add
    (HasDerivAt.fun_sum fun j _ => hf _ (col_pos h j))).sub
      ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hf _ (h i j)).const_mul ρ)

theorem bal_integral {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {f : ℝ → ℝ → ℝ} 
    (hf : ∀ a, 0 < a → IntegrableOn (f a) (Ioi 0)) :
    IntegrableOn (fun u => balance L ρ (fun a => f a u)) (Ioi 0) ∧
    (∫ u in Ioi 0, balance L ρ (fun a => f a u)) =
      balance L ρ (fun a => ∫ u in Ioi 0, f a u) := by
  have hi := integrable_finsetSum Finset.univ fun i _ => hf _ (row_pos h i)
  have hj := integrable_finsetSum Finset.univ fun j _ => hf _ (col_pos h j)
  have hk (i) := integrable_finsetSum Finset.univ fun j _ => hf _ (h i j)
  have hl := integrable_finsetSum Finset.univ fun i _ => hk i
  refine ⟨(hi.add hj).sub (hl.const_mul ρ),?_⟩
  have hij := hi.add hj
  simp only [Pi.add_def] at hij
  simp only [balance]
  rw [integral_sub hij (hl.const_mul ρ),integral_add hi hj,integral_const_mul,
    integral_finsetSum _ (fun i _ => hf _ (row_pos h i)),
    integral_finsetSum _ (fun j _ => hf _ (col_pos h j)),
    integral_finsetSum _ (fun i _ => hk i)]
  congr 2
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hf _ (h i j)

theorem kern_weighted {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {g F : ℝ → ℝ}
    (hf : ∀ a : ℝ, 0 < a → IntegrableOn (fun u => g u * bh (u/a)) (Ioi 0))
    (he : ∀ a : ℝ, 0 < a → (∫ u in Ioi 0, g u * bh (u/a)) = F a) :
    IntegrableOn (fun u => g u * kern L ρ u) (Ioi 0) ∧
    (∫ u in Ioi 0, g u * kern L ρ u) = balance L ρ F := by
  obtain ⟨hi,hv⟩ := bal_integral h ρ hf
  simp only [bal_mul] at hi hv
  exact ⟨hi,hv.trans (bal_congr h ρ he)⟩

noncomputable def capR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) :=
  π^2/6 * balance L ρ (fun a => a^2)

noncomputable def dR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) :=
  balance L ρ (fun a => a * psiR (1+a*t))

noncomputable def startR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) :=
  -eulerMascheroniConstant * (2-ρ) * totalMass L

theorem kern_int {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    IntegrableOn (fun u => u * kern L ρ u) (Ioi 0) ∧
    (∫ u in Ioi 0, u * kern L ρ u) = capR L ρ := by
  unfold capR
  rw [← bal_mul]
  exact kern_weighted (g := fun u => u) h ρ (fun _ => intable_moment_one)
    fun a ha => (int_moment_one ha).trans (mul_comm _ _)

theorem jump_int {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun u => jump t u * kern L ρ u) (Ioi 0) ∧
    (∫ u in Ioi 0, jump t u * kern L ρ u) = dR L ρ t - startR L ρ := by
  obtain ⟨hi,hv⟩ := kern_weighted h ρ (g := jump t)
    (F := fun a => a * (psiR (1+a*t) - psiR 1)) (fun _ ha => intable_jump ha ht)
    fun _ ha => psi_integral ha ht
  refine ⟨hi,hv.trans ?_⟩
  simp only [mul_sub,bal_sub,bal_linear,psiR_one,dR,startR]
  ring

theorem kern_meas {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) : Measurable (kern L ρ) := by
  unfold kern balance bh
  fun_prop

noncomputable def mTerm (W : ℝ → ℝ) (k : ℕ) (t u : ℝ) :=
  u^k * exp (-t*u) * W u

noncomputable def moment (W : ℝ → ℝ) (k : ℕ) (t : ℝ) :=
  ∫ u in Ioi 0, mTerm W k t u

theorem pow_exp_bound {a t u : ℝ} (k : ℕ) (ha : 0 < a) (ht : a ≤ t) (hu : 0 < u) :
    u^k * exp (-t*u) ≤ (k.factorial : ℝ) / a^k := by
  have hh := (pow_div_factorial_le_exp (a*u) (mul_pos ha hu).le k).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht hu.le))
  rw [mul_pow] at hh
  rw [neg_mul,exp_neg,← div_eq_mul_inv]
  have hh' := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp hh
  rw [div_le_div_iff₀ (exp_pos _) (by positivity),mul_comm,mul_comm (k.factorial:ℝ)]
  exact hh'

theorem term_bound {W : ℝ → ℝ} {a t u : ℝ} (k : ℕ) (ha : 0 < a) (ht : a ≤ t) (hu : 0 < u) :
    ‖mTerm W k t u‖ ≤ (k.factorial : ℝ) / a^k * ‖W u‖ := by
  rw [mTerm,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ u^k * exp (-t*u))]
  exact mul_le_mul_of_nonneg_right (pow_exp_bound k ha ht hu) (norm_nonneg _)

theorem term_meas {W : ℝ → ℝ} (hm : Measurable W) (k : ℕ) (t : ℝ) :
    Measurable (mTerm W k t) := by
  unfold mTerm
  fun_prop

theorem jump_deriv {K : ℝ → ℝ} (hm : Measurable K)
    (hi : IntegrableOn (fun u => u*K u) (Ioi 0))
    {t : ℝ} (ht : 0 < t) (hj : IntegrableOn (fun u => jump t u * K u) (Ioi 0)) :
    HasDerivAt (fun s => ∫ u in Ioi 0, jump s u * K u)
      (moment (fun u => u*K u) 0 t) t := by
  unfold moment
  have hm' : Measurable (fun u => u*K u) := by fun_prop
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s u => jump s u * K u) (F' := mTerm (fun u => u*K u) 0)
    (Ioi_mem_nhds ht) _ hj (term_meas hm' 0 t).aestronglyMeasurable _ hi.norm _).2
  · apply Eventually.of_forall
    intro s
    apply Measurable.aestronglyMeasurable
    unfold jump
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    intro s hs
    simpa using term_bound (W := fun v => v*K v) 0 (show 0 < s from hs) le_rfl hu
  filter_upwards with u
  intro s _
  convert (((((hasDerivAt_id' s).neg.mul_const u).exp).const_sub 1).mul_const (K u)) using 1 <;> try rfl
  simp only [mTerm,pow_zero,Pi.neg_apply]
  ring

theorem moment_nonneg {W : ℝ → ℝ} (hw : ∀ u, 0 < u → 0 ≤ W u)
    (k : ℕ) (t : ℝ) : 0 ≤ moment W k t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hu) _) (exp_pos _).le) (hw u hu)

noncomputable def productR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (g : ℝ → ℝ) :=
  (∏ i, g (rowMass L i)) * (∏ j, g (colMass L j)) / (∏ i, ∏ j, g (L i j)) ^ ρ

noncomputable def fR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) :=
  productR L ρ (fun a => Gamma (1+a*t))

noncomputable def lnR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) := log (fR L ρ t)

noncomputable def weightR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ u : ℝ) :=
  u * kern L ρ u

theorem prodR_log {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {g : ℝ → ℝ} (hg : ∀ a, 0 < a → 0 < g a) :
    0 < productR L ρ g ∧ log (productR L ρ g) = balance L ρ (fun a => log (g a)) := by
  have hr := Finset.prod_pos (s := Finset.univ) fun i _ => hg _ (row_pos h i)
  have hc := Finset.prod_pos (s := Finset.univ) fun j _ => hg _ (col_pos h j)
  have hm (i) := Finset.prod_pos (s := Finset.univ) fun j _ => hg _ (h i j)
  have he := Finset.prod_pos (s := Finset.univ) fun i _ => hm i
  have hd := rpow_pos_of_pos he ρ
  refine ⟨div_pos (mul_pos hr hc) hd,?_⟩
  simp only [productR,balance]
  rw [log_div (mul_pos hr hc).ne' hd.ne',log_mul hr.ne' hc.ne',log_rpow he,
    log_prod (fun i _ => (hg _ (row_pos h i)).ne'),
    log_prod (fun j _ => (hg _ (col_pos h j)).ne'),log_prod (fun i _ => (hm i).ne')]
  congr 2
  exact Finset.sum_congr rfl fun i _ => log_prod (fun j _ => (hg _ (h i j)).ne')

theorem fR_log {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 < fR L ρ t ∧ lnR L ρ t = balance L ρ (fun a => lg (1+a*t)) :=
  prodR_log h ρ (g := fun a => Gamma (1+a*t))
    (fun _ ha => Gamma_pos_of_pos (by positivity))

theorem lnR_D {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lnR L ρ) (dR L ρ t) t := by
  have hd (a : ℝ) (ha : 0 < a) :
      HasDerivAt (fun s => lg (1+a*s)) (a * psiR (1+a*t)) t := by
    simpa [Function.comp_def,mul_comm] using (hasD_lg (by positivity : 0 < 1+a*t)).comp t
      (((hasDerivAt_id' t).const_mul a).const_add 1)
  apply (bal_deriv (f := fun a s => lg (1+a*s)) (f' := fun a => a * psiR (1+a*t))
    h ρ hd).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs using (fR_log h ρ hs.le).2

theorem dR_D {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (dR L ρ) (moment (weightR L ρ) 0 t) t := by
  have hd := jump_deriv (kern_meas L ρ) (kern_int h ρ).1 ht (jump_int h ρ ht.le).1
  apply (hd.add_const (startR L ρ)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  simp [(jump_int h ρ hs.le).2]

theorem lnR_DD {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (lnR L ρ)) (moment (weightR L ρ) 0 t) t := by
  apply (dR_D h ρ ht).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs using (lnR_D h ρ hs).deriv

theorem weight_nonneg {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) (u : ℝ) (hu : 0 < u) : 0 ≤ weightR L ρ u :=
  mul_nonneg hu.le (kern_ge h hr hu)

theorem first_mono {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) : MonotoneOn (deriv (lnR L ρ)) (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
    (fun _ ht => (lnR_DD h ρ ht).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioi.interior_eq]
    exact fun _ ht => (lnR_DD h ρ ht).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioi.interior_eq]
  intro t ht
  rw [(lnR_DD h ρ ht).deriv]
  exact moment_nonneg (weight_nonneg h hr) 0 t

theorem lnR_convex {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ ≤ 2) : ConvexOn ℝ (Ioi 0) (lnR L ρ) := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi _)
    (fun _ ht => (lnR_D h ρ ht).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioi.interior_eq]
    exact fun _ ht => (lnR_D h ρ ht).differentiableAt.differentiableWithinAt
  rw [isOpen_Ioi.interior_eq]
  exact first_mono h hr

theorem prodR_split {m n : ℕ} (L : Fin m → Fin n → ℝ) (g : ℝ → ℝ) :
    productR L 2 g =
    (∏ i, g (rowMass L i) / ∏ j, g (L i j)) *
    (∏ j, g (colMass L j) / ∏ i, g (L i j)) := by
  rw [productR,Real.rpow_two,pow_two,Finset.prod_div_distrib,Finset.prod_div_distrib,
    Finset.prod_comm (f := fun j i => g (L i j)),div_mul_div_comm]

noncomputable def multiR {n : ℕ} (a : Fin n → ℝ) :=
  Gamma (1 + ∑ j, a j) / ∏ j, Gamma (1+a j)

noncomputable def mbetaR {n : ℕ} (a : Fin n → ℝ) :=
  (∏ j, Gamma (a j)) / Gamma (∑ j, a j)

noncomputable def factorR {n : ℕ} (a : Fin n → ℝ) := (∑ j, a j) / ∏ j, a j

noncomputable def scaledR {n : ℕ} (a : Fin n → ℝ) (t : ℝ) := fun j => a j * t

noncomputable def transR {m n : ℕ} (L : Fin m → Fin n → ℝ) := fun j i => L i j

noncomputable def multiRows {m n : ℕ} (L : Fin m → Fin n → ℝ) (t : ℝ) :=
  ∏ i, multiR (scaledR (L i) t)

noncomputable def betaRows {m n : ℕ} (L : Fin m → Fin n → ℝ) (t : ℝ) :=
  ∏ i, mbetaR (scaledR (L i) t)

noncomputable def factorsR {m n : ℕ} (L : Fin m → Fin n → ℝ) := ∏ i, factorR (L i)

noncomputable def doubleR {m n : ℕ} (L : Fin m → Fin n → ℝ) :=
  factorsR L * factorsR (transR L)

def degreeR (m n : ℕ) := 2*m*n-m-n

theorem transpose_grid {m n : ℕ} {L : Fin m → Fin n → ℝ} (h : positiveGrid L) :
    positiveGrid (transR L) := fun j i => h i j

theorem scaled_pos {n : ℕ} {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) {t : ℝ} (ht : 0 < t)
    (j : Fin n) : 0 < scaledR a t j := mul_pos (ha j) ht

theorem mbeta_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    0 < mbetaR a :=
  div_pos (Finset.prod_pos fun j _ => Gamma_pos_of_pos (ha j))
    (Gamma_pos_of_pos (Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty))

theorem fac_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    0 < factorR a :=
  div_pos (Finset.sum_pos (fun j _ => ha j) Finset.univ_nonempty)
    (Finset.prod_pos fun j _ => ha j)

def multiBetaIdentity : Prop :=
  ∀ (m : ℕ) [NeZero m] (a : Fin m → ℝ), (∀ i, 0 < a i) →
    multiR a = factorR a * (1 / mbetaR a)

theorem prove_multiBetaIdentity : multiBetaIdentity := by
  intro m _ a ha
  have hp := Finset.sum_pos (s := Finset.univ) (f := a) (fun i _ => ha i) Finset.univ_nonempty
  have he (i) : Gamma (1+a i) = a i * Gamma (a i) := by
    rw [add_comm,Gamma_add_one (ha i).ne']
  rw [multiR,factorR,mbetaR,add_comm (1:ℝ),Gamma_add_one hp.ne']
  simp_rw [he]
  rw [Finset.prod_mul_distrib,one_div,inv_div,div_mul_div_comm]

theorem mult_pos {n : ℕ} [NeZero n] {a : Fin n → ℝ} (ha : ∀ j, 0 < a j) :
    0 < multiR a := by
  rw [prove_multiBetaIdentity n a ha]
  exact mul_pos (fac_pos ha) (one_div_pos.mpr (mbeta_pos ha))

theorem betaRows_pos {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    0 < betaRows L t := Finset.prod_pos fun i _ => mbeta_pos (scaled_pos (h i) ht)

theorem multiRows_pos {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    0 < multiRows L t := Finset.prod_pos fun i _ => mult_pos (scaled_pos (h i) ht)

theorem factors_pos {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) : 0 < factorsR L := Finset.prod_pos fun i _ => fac_pos (h i)

theorem double_pos {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) : 0 < doubleR L := mul_pos (factors_pos h) (factors_pos (transpose_grid h))

theorem f_multi {m n : ℕ} (L : Fin m → Fin n → ℝ) (t : ℝ) :
    fR L 2 t = multiRows L t * multiRows (transR L) t := by
  simp only [fR,prodR_split,rowMass,colMass,Finset.sum_mul,multiRows,multiR,scaledR,transR]

theorem degree_eq {m n : ℕ} [NeZero m] [NeZero n] :
    degreeR m n = (n-1)*m + (m-1)*n := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  unfold degreeR
  apply Nat.sub_eq_of_eq_add
  apply Nat.sub_eq_of_eq_add
  calc
    2*m*n = n*m + m*n := by ring
    _ = (n-1+1)*m + (m-1+1)*n := by rw [Nat.sub_add_cancel hn,Nat.sub_add_cancel hm]
    _ = _ := by ring

theorem scaled_fac {n : ℕ} [NeZero n] (a : Fin n → ℝ) {t : ℝ} (ht : 0 < t) :
    factorR (scaledR a t) = factorR a / t^(n-1) := by
  simp only [factorR,scaledR,← Finset.sum_mul,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  have he : t^n = t^(n-1)*t := by
    rw [← pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))]
  rw [he,← mul_assoc, mul_div_mul_right _ _ ht.ne',div_div]

theorem multi_beta_row {m n : ℕ} [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    multiRows L t = factorsR L / t^((n-1)*m) / betaRows L t := by
  have he (i : Fin m) : multiR (scaledR (L i) t) =
      (factorR (L i) / t^(n-1)) / mbetaR (scaledR (L i) t) := by
    rw [prove_multiBetaIdentity n _ (scaled_pos (h i) ht),scaled_fac _ ht,mul_one_div]
  unfold multiRows
  simp_rw [he]
  rw [Finset.prod_div_distrib,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← pow_mul]
  rfl

theorem f_beta {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {t : ℝ} (ht : 0 < t) :
    fR L 2 t = doubleR L / t^(degreeR m n) / (betaRows L t * betaRows (transR L) t) := by
  rw [f_multi,multi_beta_row h ht,multi_beta_row (transpose_grid h) ht,
    div_mul_div_comm,div_mul_div_comm,degree_eq,pow_add,doubleR]

def okWeight {p : ℕ} (w : Fin p → ℝ) :=
  (∀ k, 0 < w k ∧ w k < 1) ∧ ∑ k, w k = 1

noncomputable def meanR {p : ℕ} (w y : Fin p → ℝ) := ∑ k, w k*y k

noncomputable def gMean {p : ℕ} (w y : Fin p → ℝ) (g : ℝ → ℝ) :=
  ∏ k, (g (y k))^(w k)

theorem mean_pos {p : ℕ} [NeZero p] {w y : Fin p → ℝ}
    (hw : okWeight w) (hy : ∀ k, 0 < y k) : 0 < meanR w y :=
  Finset.sum_pos (fun k _ => mul_pos (hw.1 k).1 (hy k)) Finset.univ_nonempty

theorem gMean_pos {p : ℕ} (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) {g : ℝ → ℝ} (hg : ∀ t, 0 < t → 0 < g t) :
    0 < gMean w y g := Finset.prod_pos fun k _ => rpow_pos_of_pos (hg _ (hy k)) _

theorem gMean_const {p : ℕ} {w : Fin p → ℝ} (hw : okWeight w) (y : Fin p → ℝ)
    {c : ℝ} (hc : 0 < c) : gMean w y (fun _ => c) = c := by
  rw [gMean,← Real.rpow_sum_of_pos hc,hw.2,Real.rpow_one]

theorem gMean_mul {p : ℕ} (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) {f g : ℝ → ℝ} (hf : ∀ t, 0 < t → 0 < f t)
    (hg : ∀ t, 0 < t → 0 < g t) :
    gMean w y (fun t => f t*g t) = gMean w y f * gMean w y g := by
  rw [gMean,gMean,gMean,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => Real.mul_rpow (hf _ (hy k)).le (hg _ (hy k)).le

theorem gMean_div {p : ℕ} (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) {f g : ℝ → ℝ} (hf : ∀ t, 0 < t → 0 < f t)
    (hg : ∀ t, 0 < t → 0 < g t) :
    gMean w y (fun t => f t/g t) = gMean w y f / gMean w y g := by
  rw [gMean,gMean,gMean,← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun k _ => Real.div_rpow (hf _ (hy k)).le (hg _ (hy k)).le _

theorem gMean_congr {p : ℕ} (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) {f g : ℝ → ℝ} (he : ∀ t, 0 < t → f t = g t) :
    gMean w y f = gMean w y g :=
  Finset.prod_congr rfl fun k _ => congrArg (fun x : ℝ => x^(w k)) (he _ (hy k))

def jensenF : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
      fR L 2 (meanR w y) ≤ gMean w y (fR L 2)

theorem prove_jensenF : jensenF := by
  intro m n p _ _ _ L h w y hw hy
  have hp (t : ℝ) (ht : 0 < t) := (fR_log h 2 ht.le).1
  have hh := (lnR_convex h le_rfl).map_sum_le (fun i _ => (hw.1 i).1.le) hw.2
    (fun k _ => mem_Ioi.mpr (hy k))
  simp only [smul_eq_mul,lnR] at hh
  apply (Real.log_le_log_iff (hp _ (mean_pos hw hy)) (gMean_pos w hy hp)).mp
  rw [gMean,Real.log_prod (fun k _ => (rpow_pos_of_pos (hp _ (hy k)) (w k)).ne')]
  refine hh.trans_eq (Finset.sum_congr rfl ?_)
  exact fun k _ => (log_rpow (hp _ (hy k)) (w k)).symm

-- [REPAIR] Section 5, first inequality. Use all n entries of each row
-- as in the Gamma factors, not the endpoint m of the lower lists.
-- Throughout, y is positive by the domain of logarithmic convexity.
def claim_1 : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
      multiRows (transR L) (meanR w y) / gMean w y (multiRows (transR L)) ≤
        gMean w y (multiRows L) / multiRows L (meanR w y)

theorem prove_claim_1 : claim_1 := by
  intro m n p _ _ _ L h w y hw hy
  have hr : ∀ t, 0 < t → 0 < multiRows L t := fun _ ht => multiRows_pos h ht
  have hc : ∀ t, 0 < t → 0 < multiRows (transR L) t :=
    fun _ ht => multiRows_pos (transpose_grid h) ht
  have he := prove_jensenF m n p L h w y hw hy
  rw [f_multi,gMean_congr (g := fun t => multiRows L t * multiRows (transR L) t)
    w hy (fun t _ => f_multi L t),gMean_mul w hy hr hc] at he
  rw [div_le_div_iff₀ (gMean_pos w hy hc) (hr _ (mean_pos hw hy)),mul_comm]
  exact he

noncomputable def inverseFactors {m n : ℕ} (L : Fin m → Fin n → ℝ) :=
  ∏ i, (∏ j, L i j) / (∑ j, L i j)

noncomputable def betaConst {m n p : ℕ} (L : Fin m → Fin n → ℝ) (w : Fin p → ℝ) :=
  factorsR L * factorsR (transR L) *
    ∏ k, (inverseFactors L * inverseFactors (transR L)) ^ (w k)

noncomputable def weightedPowers {p : ℕ} (d : ℕ) (w y : Fin p → ℝ) :=
  ∏ k, (y k)^((d:ℝ)*w k)

noncomputable def betaCross {m n q p : ℕ} (A : Fin m → Fin q → ℝ) (L : Fin m → Fin n → ℝ)
    (w y : Fin p → ℝ) :=
  betaRows A (meanR w y) / gMean w y (betaRows A) *
    (betaRows (transR L) (meanR w y) / gMean w y (betaRows (transR L)))

theorem inverseFactors_eq {m n : ℕ} (L : Fin m → Fin n → ℝ) :
    inverseFactors L = (factorsR L)⁻¹ := by
  simp only [inverseFactors,factorsR,factorR,← Finset.prod_inv_distrib,inv_div]

theorem betaConst_eq {m n p : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {w : Fin p → ℝ} (hw : okWeight w) : betaConst L w = 1 := by
  have hp := double_pos h
  unfold doubleR at hp
  unfold betaConst
  rw [inverseFactors_eq,inverseFactors_eq,← mul_inv,← Real.rpow_sum_of_pos (inv_pos.mpr hp),
    hw.2,Real.rpow_one,mul_inv_cancel₀ hp.ne']

theorem powers_gMean {p : ℕ} (d : ℕ) (w : Fin p → ℝ) {y : Fin p → ℝ}
    (hy : ∀ k, 0 < y k) : weightedPowers d w y = gMean w y (fun t => t^d) :=
  Finset.prod_congr rfl fun k _ => Real.rpow_natCast_mul (hy k).le d (w k)

theorem gMean_beta {m n p : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {w y : Fin p → ℝ} (hw : okWeight w) (hy : ∀ k, 0 < y k) :
    gMean w y (fR L 2) = doubleR L / weightedPowers (degreeR m n) w y /
      (gMean w y (betaRows L) * gMean w y (betaRows (transR L))) := by
  have ha (t) (ht : 0 < t) := betaRows_pos h ht
  have hb (t) (ht : 0 < t) := betaRows_pos (transpose_grid h) ht
  have hc (t : ℝ) (ht : 0 < t) := pow_pos ht (degreeR m n)
  have hd (t : ℝ) (_ : 0 < t) := double_pos h
  rw [gMean_congr w hy (g := fun t => doubleR L / t^(degreeR m n) /
    (betaRows L t * betaRows (transR L) t)) (fun _ ht => f_beta h ht)]
  rw [gMean_div w hy (f := fun t => doubleR L / t^(degreeR m n))
    (g := fun t => betaRows L t * betaRows (transR L) t)
    (fun t ht => div_pos (hd t ht) (hc t ht)) (fun t ht => mul_pos (ha t ht) (hb t ht)),
    gMean_mul w hy ha hb,gMean_div w hy hd hc,gMean_const hw y (double_pos h),
    powers_gMean _ w hy]

theorem beta_algebra {c x y a b A B : ℝ} (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B)
    (he : c / x / (a*b) ≤ c / y / (A*B)) : y / x ≤ a/A * (b/B) := by
  rw [div_div,div_div,div_le_div_iff₀ (by positivity) (by positivity)] at he
  have hl := le_of_mul_le_mul_left he hc
  rw [div_mul_div_comm,div_le_div_iff₀ hx (by positivity)]
  linarith

-- [REPAIR] Section 5, second inequality. As above take the full row.
-- Raise the weighted mean to d=2mn-m-n as in the preceding expression
-- for f at the mean, instead of summing individual powers. Keep both
-- constant products. Positivity of y comes from the domain of f.
def claim_2 : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
      betaCross L L w y ≥
        weightedPowers (degreeR m n) w y / (meanR w y)^(degreeR m n) * betaConst L w

theorem prove_claim_2 : claim_2 := by
  intro m n p _ _ _ L h w y hw hy
  have ht := mean_pos hw hy
  have hh := prove_jensenF m n p L h w y hw hy
  rw [f_beta h ht,gMean_beta h hw hy] at hh
  rw [betaConst_eq h hw,mul_one]
  have hp : 0 < weightedPowers (degreeR m n) w y :=
    Finset.prod_pos fun k _ => rpow_pos_of_pos (hy k) _
  exact beta_algebra (double_pos h) (pow_pos ht _) hp (betaRows_pos h ht)
    (betaRows_pos (transpose_grid h) ht) (gMean_pos w hy fun _ hs => betaRows_pos h hs)
    (gMean_pos w hy fun _ hs => betaRows_pos (transpose_grid h) hs) hh

noncomputable def printedRows {m n q : ℕ} (L : Fin m → Fin n → ℝ) (ι : Fin q → Fin n)
    (t : ℝ) := ∏ i, Gamma (1 + ∑ j, L i j*t) / ∏ j, Gamma (1 + L i (ι j)*t)

def jGood {p : ℕ} (w y : Fin p → ℝ) (g : ℝ → ℝ) :=
  (∀ t, 0 < t → 0 < g t) ∧ g (meanR w y) ≤ gMean w y g

theorem j_mul {p : ℕ} [NeZero p] {w y : Fin p → ℝ} (hw : okWeight w)
    (hy : ∀ k, 0 < y k) {f g : ℝ → ℝ} (hf : jGood w y f) (hg : jGood w y g) :
    jGood w y (fun t => f t * g t) := by
  refine ⟨fun t ht => mul_pos (hf.1 t ht) (hg.1 t ht),?_⟩
  rw [gMean_mul w hy hf.1 hg.1]
  exact mul_le_mul hf.2 hg.2 (hg.1 _ (mean_pos hw hy)).le (gMean_pos w hy hf.1).le

theorem j_prod {p q : ℕ} [NeZero p] {w y : Fin p → ℝ} (hw : okWeight w)
    (hy : ∀ k, 0 < y k) (s : Finset (Fin q)) {f : Fin q → ℝ → ℝ}
    (hf : ∀ i, jGood w y (f i)) : jGood w y (fun t => ∏ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp [jGood,gMean]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact j_mul hw hy (hf i) ih

theorem j_gamma {p : ℕ} [NeZero p] {w y : Fin p → ℝ} (hw : okWeight w)
    (hy : ∀ k, 0 < y k) {a : ℝ} (ha : 0 < a) :
    jGood w y (fun t => Gamma (1+a*t)) := by
  have hp (t : ℝ) (ht : 0 < t) := Gamma_pos_of_pos (by positivity : 0 < 1+a*t)
  refine ⟨hp,?_⟩
  have hh := Real.convexOn_log_Gamma.map_sum_le
    (p := fun k => 1 + a*y k) (fun i _ => (hw.1 i).1.le) hw.2
    (fun k _ => mem_Ioi.mpr (by have := hy k; positivity))
  have he : (∑ k, w k * (1+a*y k)) = 1+a*meanR w y := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib,hw.2,meanR,Finset.mul_sum]
    simp only [mul_left_comm a]
  simp only [smul_eq_mul,Function.comp_apply,he] at hh
  apply (Real.log_le_log_iff (hp _ (mean_pos hw hy))
    (gMean_pos w hy (g := fun t => Gamma (1+a*t)) hp)).mp
  rw [gMean,Real.log_prod (fun k _ => (rpow_pos_of_pos (hp _ (hy k)) (w k)).ne')]
  exact hh.trans_eq (Finset.sum_congr rfl fun k _ => (log_rpow (hp _ (hy k)) (w k)).symm)

noncomputable def missingGamma {m n q : ℕ} (L : Fin m → Fin n → ℝ)
    (ι : Fin q → Fin n) (t : ℝ) :=
  ∏ i, ∏ j ∈ Finset.univ \ Finset.univ.image ι, Gamma (1+L i j*t)

theorem printedRows_eq {m n q : ℕ} {L : Fin m → Fin n → ℝ} (h : positiveGrid L)
    {ι : Fin q → Fin n} (he : ∀ j, (ι j).val = j.val) {t : ℝ} (ht : 0 < t) :
    printedRows L ι t = multiRows L t * missingGamma L ι t := by
  have hinj : Function.Injective ι := fun i j hij => Fin.ext (by rw [← he,← he j,hij])
  rw [printedRows,multiRows,missingGamma,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  let p := fun j => Gamma (1+L i j*t)
  have hh := Finset.prod_sdiff (f := p) (Finset.subset_univ (Finset.univ.image ι))
  rw [Finset.prod_image hinj.injOn] at hh
  have hp : 0 < ∏ j ∈ Finset.univ \ Finset.univ.image ι, p j :=
    Finset.prod_pos fun j _ => Gamma_pos_of_pos (by have := h i j; positivity)
  change Gamma (1+∑ j, L i j*t) / (∏ j, p (ι j)) =
    Gamma (1+∑ j, L i j*t) / (∏ j, p j) * (∏ j ∈ Finset.univ \ Finset.univ.image ι, p j)
  rw [← hh,div_mul_eq_div_div,div_right_comm,div_mul_cancel₀ _ hp.ne']

def prefixBound : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
    ∀ {q : ℕ} (ι : Fin q → Fin n), (∀ j, (ι j).val = j.val) →
      multiRows (transR L) (meanR w y) / gMean w y (multiRows (transR L)) ≤
        gMean w y (printedRows L ι) / printedRows L ι (meanR w y)

theorem prove_prefixBound : prefixBound := by
  intro m n p _ _ _ L h w y hw hy q ι he
  have hJ : jGood w y (fR L 2) :=
    ⟨fun _ ht => (fR_log h 2 (le_of_lt ht)).1,prove_jensenF m n p L h w y hw hy⟩
  have hK : jGood w y (missingGamma L ι) :=
    j_prod hw hy Finset.univ (f := fun i t =>
      ∏ j ∈ Finset.univ \ Finset.univ.image ι, Gamma (1+L i j*t)) fun i =>
        j_prod hw hy _ (f := fun j t => Gamma (1+L i j*t)) fun j => j_gamma hw hy (h i j)
  have hr : ∀ t, 0 < t → 0 < printedRows L ι t := by
    intro t ht
    rw [printedRows_eq h he ht]
    exact mul_pos (multiRows_pos h ht) (hK.1 t ht)
  have hc : ∀ t, 0 < t → 0 < multiRows (transR L) t :=
    fun _ ht => multiRows_pos (transpose_grid h) ht
  have hp (t : ℝ) (ht : 0 < t) :
      fR L 2 t * missingGamma L ι t = printedRows L ι t * multiRows (transR L) t := by
    rw [printedRows_eq h he ht,f_multi,mul_right_comm]
  have hh := (j_mul hw hy hJ hK).2
  dsimp only at hh
  rw [hp _ (mean_pos hw hy),gMean_congr w hy
    (f := fun t => fR L 2 t * missingGamma L ι t)
    (g := fun t => printedRows L ι t * multiRows (transR L) t) hp,gMean_mul w hy hr hc] at hh
  rw [div_le_div_iff₀ (gMean_pos w hy hc) (hr _ (mean_pos hw hy)),mul_comm]
  exact hh

def firstCols (m n : ℕ) (j : Fin (min m n)) : Fin n :=
  ⟨j.val, lt_of_lt_of_le j.isLt (min_le_right m n)⟩

-- [REPAIR] Test the printed row list literally via Gamma quotients:
-- top uses all n terms. Use the first m denominators when present.
-- Prove exactly when all printed indices exist. If m>n use all n
-- available columns. No matrix size is excluded. y lies in (0,∞)
-- as required for the preceding log-convexity inequality.
def claim_3 : Prop :=
  ∀ (m n p : ℕ) [NeZero m] [NeZero n] [NeZero p] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ (w y : Fin p → ℝ), okWeight w → (∀ k, 0 < y k) →
      ((∃ ι : Fin m → Fin n, ∀ j, (ι j).val = j.val) ↔ m ≤ n) ∧
      multiRows (transR L) (meanR w y) / gMean w y (multiRows (transR L)) ≤
        gMean w y (printedRows L (firstCols m n)) / printedRows L (firstCols m n) (meanR w y)

theorem prove_claim_3 : claim_3 := by
  intro m n p _ _ _ L h w y hw hy
  refine ⟨⟨?_, ?_⟩, prove_prefixBound m n p L h w y hw hy (firstCols m n) (fun _ => rfl)⟩
  · rintro ⟨ι,he⟩
    by_contra! hn
    let j : Fin m := ⟨n,hn⟩
    exact Nat.lt_irrefl n (by simpa only [he j] using (ι j).isLt)
  intro hmn
  exact ⟨fun j => ⟨j.val,lt_of_lt_of_le j.isLt hmn⟩,fun _ => rfl⟩

end Audit.A9837
