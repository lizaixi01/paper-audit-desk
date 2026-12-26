import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9841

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

noncomputable def lg (x : ℝ) := log (Gamma x)

noncomputable def psiR := deriv lg

theorem lg_succ {x : ℝ} (hx : 0 < x) : lg (x+1) = lg x + log x := by
  rw [lg,lg,Gamma_add_one hx.ne',log_mul hx.ne' (Gamma_pos_of_pos hx).ne',add_comm]

theorem hasD_lg {x : ℝ} (hx : 0 < x) : HasDerivAt lg (psiR x) x :=
  (((Real.differentiableAt_Gamma (s := x) fun _ => ne_of_gt (by linarith)).log
    (Gamma_pos_of_pos hx).ne')).hasDerivAt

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

theorem psi_scaled_limit {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => psiR (1+a*t) - log t) atTop (𝓝 (log a)) := by
  have hh := (psi_asymp.comp (tendsto_id.const_mul_atTop ha)).add_const (log a)
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [Function.comp_def,id_eq,Real.log_mul ha.ne' ht.ne',add_comm (1 : ℝ) (a*t)]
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

noncomputable def dR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) :=
  balance L ρ (fun a => a * psiR (1+a*t))

def logCompletelyR (f : ℝ → ℝ) :=
  (∀ t : ℝ, 0 < t → 0 < f t ∧ DifferentiableAt ℝ (fun x => log (f x)) t) ∧
    ∀ (k : ℕ) (t : ℝ), 0 < t →
      DifferentiableAt ℝ (iteratedDeriv (k+1) (fun x => log (f x))) t ∧
      0 ≤ (-1:ℝ)^(k+1) * iteratedDeriv (k+1) (fun x => log (f x)) t

noncomputable def productR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) (g : ℝ → ℝ) :=
  (∏ i, g (rowMass L i)) * (∏ j, g (colMass L j)) / (∏ i, ∏ j, g (L i j)) ^ ρ

noncomputable def fR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) :=
  productR L ρ (fun a => Gamma (1+a*t))

noncomputable def lnR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ t : ℝ) := log (fR L ρ t)

noncomputable def entropyR {m n : ℕ} (L : Fin m → Fin n → ℝ) (ρ : ℝ) :=
  log (productR L ρ (fun a => a ^ a))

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

theorem entropy_eq {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    entropyR L ρ = balance L ρ (fun a => a * log a) :=
  (prodR_log h ρ (g := fun a => a^a) (fun a ha => rpow_pos_of_pos ha a)).2.trans
    (bal_congr h ρ fun a ha => log_rpow ha a)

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

theorem bal_limit {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) {l : Filter ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ a, 0 < a → Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun s => balance L ρ (fun a => f a s)) l (𝓝 (balance L ρ g)) :=
  ((tendsto_finsetSum _ fun i _ => hf _ (row_pos h i)).add
    (tendsto_finsetSum _ fun j _ => hf _ (col_pos h j))).sub
      ((tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => hf _ (h i j)).const_mul ρ)

theorem first_asymp {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) (ρ : ℝ) :
    Tendsto (fun t => deriv (lnR L ρ) t - (2-ρ) * totalMass L * log t) atTop
      (𝓝 (entropyR L ρ)) := by
  rw [entropy_eq h]
  have hb := bal_limit h ρ (f := fun a t => a * (psiR (1+a*t) - log t))
    (g := fun a => a * log a) (l := atTop) fun a ha => (psi_scaled_limit ha).const_mul a
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simp only [mul_sub,bal_sub,bal_linear,(lnR_D h ρ ht).deriv,dR]

theorem first_inf_lt {m n : ℕ} [NeZero m] [NeZero n] {L : Fin m → Fin n → ℝ}
    (h : positiveGrid L) {ρ : ℝ} (hr : ρ < 2) : Tendsto (deriv (lnR L ρ)) atTop atTop := by
  have hh := (first_asymp h ρ).add_atTop
    (tendsto_log_atTop.const_mul_atTop (mul_pos (sub_pos.mpr hr) (total_pos h)))
  simpa only [sub_add_cancel] using hh

-- §2, (2.2), with α and β as explicit parameters. The reported
-- assertion is the object of the criticism, not an assertion that
-- the present authors themselves endorse.
noncomputable def ratioG {m n : ℕ} (L : Fin m → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (t : ℝ) : ℝ :=
  (∏ i, Gamma (a i*t+1)) * (∏ j, Gamma (b j*t+1)) /
   (∏ i, ∏ j, Gamma (L i j*t+1))

-- [REPAIR] Prove the mathematical obstruction to the reported proof,
-- without guessing which line of the cited paper is in error. For every
-- admissible choice the conclusion itself fails already at derivative
-- order one. The explicit divergence is an additional conclusion,
-- as also follows by taking ρ=1 in the limiting argument in §4.
def claim_1 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n] (L : Fin m → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ),
  (∀ i, 0 < a i ∧ a i ≤ 1) → (∀ j, 0 < b j ∧ b j ≤ 1) →
  (∀ i j, 0 < L i j ∧ L i j ≤ 1) →
  (∀ i, ∑ j, L i j = a i) → (∀ j, ∑ i, L i j = b j) →
  (∑ i, a i) = (∑ j, b j) → (∑ j, b j) = ∑ i, ∑ j, L i j →
  (∑ i, ∑ j, L i j) = (∑ j, ∑ i, L i j) → (∑ j, ∑ i, L i j) ≤ 1 →
  (∀ t, 0 < t → 0 < ratioG L a b t) ∧
  Tendsto (deriv (fun t => log (ratioG L a b t))) atTop atTop ∧
  (∀ᶠ t in atTop, 0 < t ∧ 0 < deriv (fun x => log (ratioG L a b x)) t) ∧
  ¬ logCompletelyR (ratioG L a b)

theorem prove_claim_1 : claim_1 := by
  intro m n hm hn L a b _ _ h ha hb _ _ _ _
  have hp : positiveGrid L := fun i j => (h i j).1
  have he : ratioG L a b = fR L 1 := by
    have ea : a = rowMass L := funext (fun i => (ha i).symm)
    have eb : b = colMass L := funext (fun j => (hb j).symm)
    funext t
    simp only [ea,eb,ratioG,fR,productR,Real.rpow_one,add_comm (1:ℝ)]
  rw [he]
  have ht := first_inf_lt hp (by norm_num : (1:ℝ) < 2)
  have hx := (eventually_gt_atTop (0:ℝ)).and (ht.eventually (eventually_gt_atTop (0:ℝ)))
  refine ⟨fun t h => (fR_log hp 1 h.le).1,ht,hx,?_⟩
  intro hl
  obtain ⟨t,ht',hd⟩ := hx.exists
  have hh := (hl.2 0 t ht').2
  change 0 ≤ (-1:ℝ)^(0+1:ℕ) * iteratedDeriv (0+1) (lnR L 1) t at hh
  rw [iteratedDeriv_succ,iteratedDeriv_zero,pow_one,neg_one_mul] at hh
  exact hd.not_ge (neg_nonneg.mp hh)

end Audit.A9841
