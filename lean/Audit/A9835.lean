import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9835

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

theorem total_pos {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) : 0 < totalMass L :=
  Finset.sum_pos (fun i _ => row_pos h i) Finset.univ_nonempty

noncomputable def bh (x : ℝ) := 1 / (exp x - 1)

noncomputable def ih (x : ℝ) := if x = 0 then 0 else bh (1 / x)

noncomputable def br (x : ℝ) := exp (1 / x) * (1 - 2*x) + 2*x + 1

noncomputable def br1 (x : ℝ) := 2 - exp (1 / x) * (1 / x^2 - 2 / x + 2)

noncomputable def ih1 (x : ℝ) := exp (1 / x) / ((exp (1 / x) - 1)^2 * x^2)

noncomputable def ih2 (x : ℝ) := exp (1 / x) * br x / ((exp (1 / x) - 1)^3 * x^4)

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

def boundTwo : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x : ℝ, 0 < x →
    (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) ≥ 2 * allTerms L x

theorem prove_boundTwo : boundTwo := by
  intro m n _ _ L h x hx
  linarith [rows_ge h hx,cols_ge h hx]

theorem bal_mul {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ c : ℝ) (f : ℝ → ℝ) :
    balance L ρ (fun a => c * f a) = c * balance L ρ f := by
  simp only [balance,← Finset.mul_sum]
  ring

theorem bal_linear {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ c : ℝ) :
    balance L ρ (fun a => a * c) = (2-ρ) * totalMass L * c := by
  simp only [balance,rowMass,colMass,totalMass,← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun j i => L i j)]
  ring

theorem bal_limit {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {l : Filter ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ a, 0 < a → Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun s => balance L ρ (fun a => f a s)) l (𝓝 (balance L ρ g)) :=
  ((tendsto_finsetSum _ fun i _ => hf _ (row_pos h i)).add
    (tendsto_finsetSum _ fun j _ => hf _ (col_pos h j))).sub
      ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hf _ (h i j)).const_mul ρ)

theorem bh_small {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => t*bh (t/a)) (𝓝[>] 0) (𝓝 a) := by
  have hd := (((hasDerivAt_id' (0:ℝ)).div_const a).exp).tendsto_slope_zero_right
  simp only [zero_div,exp_zero,one_mul,zero_add,smul_eq_mul] at hd
  have hh := hd.inv₀ (by positivity)
  rw [one_div,inv_inv] at hh
  refine hh.congr' (Eventually.of_forall fun t => ?_)
  simp only [bh,mul_inv_rev,inv_inv,one_div,mul_comm]

theorem sharpEveryR :
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ c : ℝ, (∀ x : ℝ, 0 < x →
      (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) ≥ c * allTerms L x) ↔ c ≤ 2 := by
  intro m n _ _ L h c
  constructor
  · intro hc
    have hl := bal_limit h c (f := fun a t => t*bh (t/a)) (g := fun a => a)
      (fun a ha => bh_small ha)
    have ho : 0 ≤ balance L c (fun a => a) := by
      apply ge_of_tendsto hl
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [bal_mul]
      exact mul_nonneg (le_of_lt ht) (sub_nonneg.mpr (hc t ht))
    have he := bal_linear L c 1
    simp only [mul_one] at he
    rw [he] at ho
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left ho (total_pos h))
  intro hc t ht
  exact (mul_le_mul_of_nonneg_right hc (terms_pos h ht).le).trans (prove_boundTwo _ _ L h t ht)

def admissibleConstant (c : ℝ) : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ x : ℝ, 0 < x →
      (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) ≥ c * allTerms L x

-- Section 6.3 asks whether a larger constant can replace 2 in (3.1).
def canIncrease : Prop := ∃ c : ℝ, 2 < c ∧ admissibleConstant c

-- [REPAIR] State the question separately above. What follows is its
-- answer, not a claim that the paper had proved this answer. Sharpness
-- includes validity at 2. In addition, even with any one positive matrix
-- fixed, every increase fails for all sufficiently small positive x.
def claim_1 : Prop :=
  admissibleConstant 2 ∧ ¬ canIncrease ∧
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ), positiveGrid L →
    ∀ c : ℝ, 2 < c → ∀ᶠ x in 𝓝[>] (0:ℝ),
      (∑ i, bh (x / rowMass L i)) + (∑ j, bh (x / colMass L j)) < c * allTerms L x

theorem prove_claim_1 : claim_1 := by
  refine ⟨prove_boundTwo, ?_, ?_⟩
  · rintro ⟨c,hc,h⟩
    let A : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
    have ha : positiveGrid A := fun _ _ => one_pos
    exact hc.not_ge ((sharpEveryR 1 1 A ha c).mp (h 1 1 A ha))
  intro m n _ _ L h c hc
  have hl := bal_limit h c (f := fun a t => t*bh (t/a)) (g := fun a => a)
      (fun a ha => bh_small ha)
  have he := bal_linear L c 1
  simp only [mul_one] at he
  have hneg : balance L c (fun a => a) < 0 := by
    rw [he]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hc) (total_pos h)
  filter_upwards [hl.eventually (gt_mem_nhds hneg), self_mem_nhdsWithin] with t ht hp
  change balance L c (fun a => t * bh (t/a)) < 0 at ht
  rw [bal_mul] at ht
  have pos : 0 < t := hp
  exact sub_neg.mp (neg_of_mul_neg_right ht pos.le)

end Audit.A9835
