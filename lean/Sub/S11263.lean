import Audit.A11238
import Audit.A11238s3
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11263

open Audit.A11238 Audit.A11238s3 Filter MeasureTheory
open scoped Topology

theorem positive174 {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (p : ℝ)
    {n : ℕ} (r : Fin n → ℝ) : mmGain p a s r = g174 p a s r := by
  unfold mmGain g174
  apply Finset.sum_congr rfl
  intro i _
  have he : ∀ x, mmE1 x = exponentialIntegral174 x := by
    intro x
    simp only [mmE1,exponentialIntegral174,neg_mul]
  simp only [mmTerm,ite_eq_right ha.ne',ite_eq_right hs.ne',mmF,he]
  ring

theorem profile174 (r : (n : ℕ) → Fin n → ℝ) : array174 r ↔ MmProfile r := by
  constructor
  · rintro ⟨hr,B,c,hB,hc,ht⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 ht
    refine ⟨hr,?_,c,hc,ht.mono (fun _ h => h.2)⟩
    have hbound (k : ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ n ≤ k, ∀ i, r n i ≤ M := by
      induction k with
      | zero =>
        refine ⟨1,one_pos,?_⟩
        intro n hn
        rw [Nat.eq_zero_of_le_zero hn]
        exact fun i => Fin.elim0 i
      | succ k ih =>
        obtain ⟨b,hb,h⟩ := ih
        obtain ⟨z,hz⟩ := (Set.finite_range (r (k+1))).bddAbove
        refine ⟨max b z,lt_of_lt_of_le hb (le_max_left _ _),?_⟩
        intro n hn i
        rcases Nat.eq_or_lt_of_le hn with he|hl
        · subst n
          exact le_max_of_le_right (hz (Set.mem_range_self i))
        · exact le_max_of_le_left (h n (Nat.le_of_lt_succ hl) i)
    obtain ⟨z,hz,hh⟩ := hbound N
    refine ⟨max B z,lt_of_lt_of_le hB (le_max_left _ _),fun n i => ?_⟩
    rcases le_total n N with hn|hn
    · exact le_max_of_le_right (hh n hn i)
    · exact le_max_of_le_left ((hN n hn).1 i)
  · rintro ⟨hr,⟨B,hB,h⟩,c,hc,ht⟩
    exact ⟨hr,B,c,hB,hc,ht.mono fun n hn => ⟨h n,hn⟩⟩

theorem diverge174 {α : Type} {l : Filter α} {g : α → ℝ}
    (hg : Tendsto g l atTop) {u b : ℝ} (hu : 0 < u) (hb : 0 ≤ b) :
    Tendsto (fun t => mmRate u b (g t)) l
      (if b = 0 then atTop else 𝓝 (u * Real.logb 2 (1 + 1/b))) := by
  by_cases hz : b = 0
  · subst b
    have hi := (Real.tendsto_logb_atTop (show (1:ℝ)<2 by norm_num)).comp
      (tendsto_atTop_add_const_left l 1 hg)
    simpa [mmRate,Function.comp_def] using hi.const_mul_atTop hu
  · have hp := lt_of_le_of_ne hb (Ne.symm hz)
    rw [ite_eq_right hz]
    have h0 : Tendsto (fun n => 1 / g n) l (𝓝 0) := tendsto_const_nhds.div_atTop hg
    have h1 : Tendsto (fun n => g n / (1 + b * g n)) l (𝓝 (1 / b)) := by
      have h2 := (tendsto_const_nhds (x:=(1:ℝ))).div (h0.add_const b)
        (show 0 + b ≠ 0 by positivity)
      rw [zero_add] at h2
      apply h2.congr'
      filter_upwards [hg.eventually (eventually_gt_atTop 0)] with n hn
      change 1 / (1/g n + b) = g n / (1 + b*g n)
      field_simp
    have hlog := (tendsto_const_nhds.add h1).logb (b:=2) (show 1 + 1 / b ≠ 0 by positivity)
    exact hlog.const_mul u

theorem ideal174 (p s : ℝ) {n : ℕ} (r : Fin n → ℝ) :
    mmGain p 0 s r = p * ((∑ i, r i) / s) := by
  simp only [mmGain,mmTerm,ite_true,← Finset.sum_div,← Finset.mul_sum]
  ring

theorem noNoise174 {a : ℝ} (ha : 0 < a) (p : ℝ) {n : ℕ} (r : Fin n → ℝ) :
    mmGain p a 0 r = (n:ℝ)/a := by
  simp [mmGain,mmTerm,ha.ne',div_eq_mul_inv]

theorem idealMany174 {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    {r : (n : ℕ) → Fin n → ℝ} (hr : MmProfile r) :
    Tendsto (fun n => mmGain p 0 s (r n)) atTop atTop := by
  simp only [ideal174]
  rcases hr.2.2 with ⟨c,hc,h⟩
  have hl := tendsto_atTop_mono' atTop h (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  simpa only [div_eq_mul_inv] using (hl.atTop_mul_const (inv_pos.mpr hs)).const_mul_atTop hp

open Real Set

theorem shift174 (x : ℝ) (f : ℝ → ℝ) :
    (∫ s : ℝ in Ioi 0, f (s+x)) = ∫ t : ℝ in Ioi x, f t := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self ((Ioi x).indicator f) x]
  apply integral_congr_ae
  filter_upwards with t
  simp [Set.indicator,mem_Ioi]

noncomputable def H174 (x s : ℝ) := s / (s+x) * exp (-s)

theorem good174 {x s : ℝ} (hx : 0 ≤ x) (hs : 0 < s) :
    0 ≤ H174 x s ∧ ‖H174 x s‖ ≤ exp (-s) := by
  unfold H174
  have hp : 0 ≤ s / (s+x) * exp (-s) := by positivity
  refine ⟨hp,?_⟩
  rw [Real.norm_eq_abs,abs_of_nonneg hp]
  exact mul_le_of_le_one_left (exp_pos _).le (div_le_one_of_le₀ (le_add_of_nonneg_right hx) (by positivity))

theorem int174 {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (H174 x) (Ioi 0) := by
  apply (integrableOn_exp_neg_Ioi 0).mono'
  · unfold H174
    exact (by fun_prop : Measurable (fun s : ℝ => s / (s+x) * exp (-s))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (good174 hx hs).2

theorem subst174 {x : ℝ} (hx : 0 < x) :
    1 - x * exp x * exponentialIntegral174 x = ∫ s in Ioi (0:ℝ), H174 x s := by
  let g : ℝ → ℝ := fun u => x * exp x * (exp (-u) / u)
  have he : x * exp x * exponentialIntegral174 x = ∫ u in Ioi x, g u := by
    have h := integral_comp_mul_right_Ioi g 1 hx
    rw [one_mul, smul_eq_mul] at h
    have e : (∫ u in Ioi x, g u) = x * ∫ t in Ioi 1, g (t*x) := by
      rw [h,← mul_assoc,mul_inv_cancel₀ hx.ne',one_mul]
    rw [e,exponentialIntegral174,← integral_const_mul,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    change x * exp x * (exp (-t*x)/t) = x * g (t*x)
    dsimp [g]
    rw [neg_mul]
    field_simp
  have hdiff : x * exp x * exponentialIntegral174 x =
      ∫ s in Ioi (0:ℝ), exp (-s) - H174 x s := by
    rw [he,← shift174]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    dsimp [g,H174]
    rw [neg_add,exp_add]
    have h := Real.exp_pos x
    rw [exp_neg x]
    field_simp
    ring
  rw [integral_sub (integrableOn_exp_neg_Ioi 0) (int174 hx.le),
    integral_exp_neg_Ioi,neg_zero,Real.exp_zero] at hdiff
  linarith only [hdiff]

theorem bound174 {x : ℝ} (hx : 0 < x) :
    exp (-1) / (1+x) ≤ ∫ s in Ioi (0:ℝ), H174 x s := by
  have h01 : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hg := int174 hx.le
  calc
    _ = ∫ s in Ioi (1:ℝ), (1 / (1+x)) * exp (-s) := by
      rw [integral_const_mul,integral_exp_neg_Ioi,one_div,div_eq_mul_inv,mul_comm]
    _ ≤ ∫ s in Ioi (1:ℝ), H174 x s := by
      apply setIntegral_mono_on ((integrableOn_exp_neg_Ioi 1).const_mul _) (hg.mono_set h01) measurableSet_Ioi
      intro s hs
      have hs1 : 1 < s := hs
      unfold H174
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    _ ≤ _ := by
      apply setIntegral_mono_set hg _ (Filter.Eventually.of_forall fun _ h => h01 h)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact (good174 hx.le hs).1

theorem formula174 {p a v r : ℝ} (hp : 0 < p) (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    1 - (v * exp (v / (p * a * r))) / (p * a * r) * exponentialIntegral174 (v / (p * a * r)) =
     ∫ s in Ioi (0:ℝ), H174 (v/(p*a*r)) s := by
  rw [← subst174 (by positivity)]
  ring

theorem many174 {a v p : ℝ} (ha : 0 < a) (hv : 0 < v) (hp : 0 < p)
    {r : (n : ℕ) → Fin n → ℝ} (hr : array174 r) :
    Tendsto (fun n => g174 p a v (r n)) atTop atTop := by
  rcases hr with ⟨hr,B,c,hB,hc,h⟩
  let D := exp (-1) * p / (p*a*B + v)
  have hD : 0 < D := by unfold D; positivity
  apply tendsto_atTop_mono' atTop _ ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop
    hc |>.const_mul_atTop hD)
  filter_upwards [h] with n hn
  refine (mul_le_mul_of_nonneg_left hn.2 hD.le).trans ?_
  rw [Finset.mul_sum]
  unfold g174
  apply Finset.sum_le_sum
  intro i _
  have hi := hr n i
  rw [formula174 hp ha hv hi]
  calc
    _ ≤ exp (-1) * p / (p*a*r n i + v) * r n i := by
      apply mul_le_mul_of_nonneg_right _ hi.le
      unfold D
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      gcongr
      exact hn.1 i
    _ = 1 / a * (exp (-1) / (1 + v / (p*a*r n i))) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (bound174 (by positivity)) (by positivity)

theorem toFirst174 (h : Audit.A11238s3.claim_1) : Audit.A11238.claim_3 := by
  intro b a s u hb ha hs has hu
  by_cases hz : u = 0
  · subst u
    simp [MmLimits,mmRate]
  have hpos := lt_of_le_of_ne hu (Ne.symm hz)
  constructor
  · intro n hn r hr
    rw [ite_eq_right hz]
    rcases ha.eq_or_lt with ha|ha
    · subst a
      have hs' := has.resolve_left (lt_irrefl 0)
      have hp : 0 < ∑ i, r i := by
        haveI : NeZero n := ⟨hn.ne'⟩
        exact Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty
      have ht : Tendsto (fun p => mmGain p 0 s r) atTop atTop := by
        simp only [ideal174]
        exact tendsto_id.atTop_mul_const (div_pos hp hs')
      have e : (n:ℝ)/(0 + b*n) = 1/b := by
        rw [zero_add,mul_comm b,div_mul_eq_div_div,div_self (by positivity : (n:ℝ) ≠ 0)]
      simpa only [true_and,eq_self,e] using diverge174 ht hpos hb
    · rw [ite_eq_right (show ¬ (a = 0 ∧ b = 0) from fun q => ha.ne' q.1)]
      rcases hs.eq_or_lt with hs|hs
      · subst s
        have e : ((n:ℝ)/a) / (1+b*((n:ℝ)/a)) = (n:ℝ)/(a+b*n) := by field_simp
        simp only [noNoise174 ha,mmRate,e]
        exact tendsto_const_nhds
      · have ht := (h 0 1 0 0 1 rfl one_pos a b s ha hb hs).1 n r hn hr
        simp only [Nat.cast_one,div_one,one_mul,cap174] at ht
        simp only [mmRate,positive174 ha hs]
        exact ht.const_mul u
  · intro p hp r hr
    rw [ite_eq_right hz]
    rcases ha.eq_or_lt with ha|ha
    · subst a
      exact diverge174 (idealMany174 hp (has.resolve_left (lt_irrefl 0)) hr) hpos hb
    rcases hs.eq_or_lt with hs|hs
    · subst s
      have ht : Tendsto (fun n => mmGain p a 0 (r n)) atTop atTop := by
        simpa only [noNoise174 ha,div_eq_mul_inv] using
          (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (inv_pos.mpr ha)
      exact diverge174 ht hpos hb
    rcases hb.eq_or_lt with hb|hb
    · subst b
      have ht : Tendsto (fun n => mmGain p a s (r n)) atTop atTop := by
        simp only [positive174 ha hs]
        exact many174 ha hs hp ((profile174 r).mpr hr)
      exact diverge174 ht hpos le_rfl
    rw [ite_eq_right hb.ne']
    have ht := (h 0 1 0 0 1 rfl one_pos a b s ha hb.le hs).2 hb p r hp ((profile174 r).mpr hr)
    simp only [Nat.cast_one,div_one,one_mul,cap174] at ht
    simp only [mmRate,positive174 ha hs]
    exact ht.const_mul u

theorem solution : Audit.A11238.claim_3 ↔ Audit.A11238s3.claim_1 := by
  refine ⟨?_,toFirst174⟩
  intro h up ud dp dd T _ _ a b s ha hb hs
  have h1 := h b a s 1 hb ha.le hs.le (.inl ha) zero_le_one
  constructor
  · intro n r hn hr
    have ht := h1.1 n hn r hr
    rw [ite_eq_right one_ne_zero,ite_eq_right (show ¬ (a = 0 ∧ b = 0) from fun q => ha.ne' q.1)] at ht
    simp only [mmRate,positive174 ha hs,one_mul] at ht
    exact ht.const_mul ((ud:ℝ)/T)
  · intro hb' p r hp hr
    have ht := h1.2 p hp r ((profile174 r).mp hr)
    rw [ite_eq_right one_ne_zero,ite_eq_right hb'.ne'] at ht
    simp only [mmRate,positive174 ha hs,one_mul] at ht
    exact ht.const_mul ((ud:ℝ)/T)

end Sub.S11263
