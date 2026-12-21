import Mathlib
import Audit.A8487

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9289

open Filter Topology MeasureTheory
open scoped Interval

open Audit.A8487

lemma Hf_scale (a t k : ℝ) (hk : 0 < k) : k * Hf a (k * t) = Hf (a / k) t := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have e1 : a / k = 0 ↔ a = 0 := by
    rw [div_eq_zero_iff, or_iff_left hk0]
  have e2 : 0 < a / k ↔ 0 < a := by
    constructor
    · intro h
      rcases (div_pos_iff.mp h) with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact absurd h2 (not_lt_of_gt hk)
    · intro h; exact div_pos h hk
  simp only [Hf, e1, e2]
  split_ifs with h1 h2
  · rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hk0, one_mul]
  · rw [show a / k - t = (a - k * t) / k by field_simp, one_div_div, div_eq_mul_inv, one_mul,
      div_eq_mul_inv]
  · rw [show -(a / k) + t = (-a + k * t) / k by field_simp, one_div_div, div_eq_mul_inv,
      one_mul, div_eq_mul_inv]

lemma Hf_neg (a t : ℝ) :
    Hf a (-t) = (if a = 0 then (-1 : ℝ) else 1) * Hf (-a) t := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Hf, neg_zero, eq_self_iff_true, ite_true]
    rw [one_div, one_div, inv_neg, neg_one_mul]
  · have ha0' : -a ≠ 0 := neg_ne_zero.mpr ha0
    by_cases ha : 0 < a
    · have h1 : ¬ 0 < -a := not_lt.mpr (neg_nonpos.mpr (le_of_lt ha))
      simp only [Hf, ha0, if_false, ha, if_true, ha0', h1, if_false]
      rw [sub_neg_eq_add, neg_neg, one_mul]
    · have h1 : 0 < -a := by
        rcases lt_or_gt_of_ne ha0 with h | h
        · exact neg_pos.mpr h
        · exact absurd h ha
      simp only [Hf, ha0, if_false, ha, if_false, ha0', h1, if_true]
      rw [← sub_eq_add_neg, one_mul]

lemma not_all_zero_of_getLast_ne {m : List ℝ} (hm : m.getLast? ≠ some 0)
    (hne : m ≠ []) : ¬ m.all (fun a => a == 0) := by
  intro hall
  apply hm
  cases m with
  | nil => exact absurd rfl hne
  | cons a rest =>
      have hlast : (a :: rest).getLast (List.cons_ne_nil a rest) ∈ (a :: rest) :=
        List.getLast_mem (List.cons_ne_nil a rest)
      have h0 : (a :: rest).getLast (List.cons_ne_nil a rest) = 0 := by
        have h := (List.all_eq_true.mp hall) _ hlast
        exact beq_iff_eq.mp h
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil a rest)]
      exact congrArg some h0

lemma getLast_map_ne {m : List ℝ} (hm : m.getLast? ≠ some 0) (k : ℝ) (hk : k ≠ 0) :
    (m.map (fun a => a / k)).getLast? ≠ some 0 := by
  rw [List.getLast?_map]
  cases hgl : m.getLast? with
  | none => simp
  | some c =>
      have hc0 : c ≠ 0 := fun hc => hm (hgl.trans (congrArg some hc))
      simp only [Option.map_coe']
      intro h
      exact div_ne_zero hc0 hk (Option.some.inj h)

lemma getLast_map_neg {m : List ℝ} (hm : m.getLast? ≠ some 0) :
    (m.map (fun a => -a)).getLast? ≠ some 0 := by
  rw [List.getLast?_map]
  cases hgl : m.getLast? with
  | none => simp
  | some c =>
      have hc0 : c ≠ 0 := fun hc => hm (hgl.trans (congrArg some hc))
      simp only [Option.map_coe']
      intro h
      exact hc0 (neg_eq_zero.mp (Option.some.inj h))

lemma H_cons_unfold (a : ℝ) (rest : List ℝ) (x : ℝ)
    (h : ¬ (a :: rest).all (fun m => m == 0)) :
    H (a :: rest) x = ∫ y in (0 : ℝ)..x, Hf a y * H rest y := by
  simp [H, h]

lemma H_scale_aux : ∀ (m : List ℝ), m.getLast? ≠ some 0 →
    ∀ (x k : ℝ), 0 < k → H m (k * x) = H (m.map (fun a => a / k)) x := by
  intro m
  induction m with
  | nil => intro _ x k _; rfl
  | cons a rest ih =>
      intro hm x k hk
      have hk0 : k ≠ 0 := ne_of_gt hk
      cases rest with
      | nil =>
          have ha : a ≠ 0 := by simpa using hm
          have h1 : ¬ ([a].all (fun m => m == 0)) := by simp [ha]
          have h2 : ¬ ([a / k].all (fun m => m == 0)) := by
            simp [div_ne_zero ha hk0]
          simp only [List.map_cons, List.map_nil]
          rw [H_cons_unfold a [] (k * x) h1, H_cons_unfold (a / k) [] x h2]
          simp only [H, mul_one]
          have e : ∫ y in (0 : ℝ)..k * x, Hf a y
              = k * ∫ t in (0 : ℝ)..x, Hf a (k * t) := by
            have h := intervalIntegral.mul_integral_comp_mul_left
              (f := fun y => Hf a y) (c := k) (a := 0) (b := x)
            simpa using h.symm
          rw [e, ← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t _
          exact Hf_scale a t k hk
      | cons b rest' =>
          have hrest : (b :: rest').getLast? ≠ some 0 := by simpa using hm
          have hall : ¬ ((a :: b :: rest').all (fun m => m == 0)) :=
            not_all_zero_of_getLast_ne hm (List.cons_ne_nil _ _)
          have hall' : ¬ (((a :: b :: rest').map (fun a => a / k)).all (fun m => m == 0)) :=
            not_all_zero_of_getLast_ne (getLast_map_ne hm k hk0) (by simp)
          have hall'' : ¬ (((a / k) :: (b / k) :: rest'.map (fun a => a / k)).all
              (fun m => m == 0)) := hall'
          simp only [List.map_cons]
          rw [H_cons_unfold a (b :: rest') (k * x) hall,
            H_cons_unfold (a / k) ((b / k) :: rest'.map (fun a => a / k)) x hall'']
          have e : ∫ y in (0 : ℝ)..k * x, Hf a y * H (b :: rest') y
              = k * ∫ t in (0 : ℝ)..x, Hf a (k * t) * H (b :: rest') (k * t) := by
            have h := intervalIntegral.mul_integral_comp_mul_left
              (f := fun y => Hf a y * H (b :: rest') y) (c := k) (a := 0) (b := x)
            simpa using h.symm
          rw [e, ← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro t _
          simp only [← mul_assoc, Hf_scale a t k hk, ih hrest t k hk, List.map_cons]

lemma H_neg_aux : ∀ (m : List ℝ), m.getLast? ≠ some 0 →
    ∀ (x : ℝ), H m (-x) = (-1 : ℝ) ^ (m.length - (m.filter (fun a => a = 0)).length) *
      H (m.map (fun a => -a)) x := by
  intro m
  induction m with
  | nil => intro _ x; simp [H]
  | cons a rest ih =>
      intro hm x
      have hrest : rest.getLast? ≠ some 0 := by
        intro h
        apply hm
        rw [List.getLast?_cons, h, Option.getD_some]
      have hall : ¬ ((a :: rest).all (fun m => m == 0)) :=
        not_all_zero_of_getLast_ne hm (List.cons_ne_nil _ _)
      have hall_neg : ¬ (((-a) :: rest.map (fun a => -a)).all (fun m => m == 0)) :=
        not_all_zero_of_getLast_ne (getLast_map_neg hm) (List.cons_ne_nil _ _)
      have hexp : (-1 : ℝ) ^ ((a :: rest).length - ((a :: rest).filter (fun a => a = 0)).length)
          = -((if a = 0 then (-1 : ℝ) else 1) *
            (-1 : ℝ) ^ (rest.length - (rest.filter (fun a => a = 0)).length)) := by
        have hle : (rest.filter (fun a => a = 0)).length ≤ rest.length :=
          List.length_filter_le _ _
        by_cases ha : a = 0
        · simp [ha]
        · have hex : rest.length + 1 - (rest.filter (fun a => a = 0)).length
              = (rest.length - (rest.filter (fun a => a = 0)).length) + 1 := by omega
          simp [ha, hex, pow_succ]
      simp only [List.map_cons]
      rw [H_cons_unfold a rest (-x) hall, H_cons_unfold (-a) (rest.map (fun a => -a)) x hall_neg]
      have hsub : ∫ y in (0 : ℝ)..(-x), Hf a y * H rest y
          = -∫ t in (0 : ℝ)..x, Hf a (-t) * H rest (-t) := by
        have h := intervalIntegral.mul_integral_comp_mul_left
          (f := fun y => Hf a y * H rest y) (c := (-1 : ℝ)) (a := 0) (b := x)
        simpa using h.symm
      rw [hsub, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      simp only [Hf_neg a t, ih hrest t, hexp]
      ring

theorem prove_claim_1 : Audit.A8487.claim_1 := by
  intro m x k _ hm _ hk _
  exact H_scale_aux m hm x k hk

theorem prove_claim_2 : Audit.A8487.claim_2 := by
  intro m x _ hm _ _
  exact H_neg_aux m hm x

-- Counterexample to the re-formalised Lemma 3.1: m = [2,1,0], x = 1/2.
-- The tail [1,0] is exceptional, so the induction in the printed
-- Lemma 3.1 silently uses the wrong branch for it: the last term of the
-- formula should carry a minus sign (see the paper's Lemma 3.4 with b = 1).
-- Two independent numeric checks (scipy, mpmath at 30 digits) give
-- RHS - LHS = 2 * H_[1,0,-1](1/2) = 0.357032622438433... > 0.
-- Below: the corrected identity with the minus sign, positivity of
-- H_[1,0,-1](1/2), and the resulting refutation of Audit.A8487.claim_3.
-- The analytic core is integrability of (log t)/(1-t) on (0,3/2):
-- near 0 it is dominated by a multiple of |log t|, and on [1/2,3/2]
-- it is bounded, since |log t| is at most 2|1-t| there (the value
-- at t = 1 is 0 in the iterated integral, a removable singularity).

-- The integrand of H_[1,0].
noncomputable def logDivOneSub (t : ℝ) : ℝ := Real.log t / (1 - t)

-- The integrand of H_[0,-1].
noncomputable def logOneAddDiv (t : ℝ) : ℝ := Real.log (1 + t) / t

-- Unfolding of Audit.A8487.H on a cons cell that is not all zeros.
lemma H_cons (a : ℝ) (rest : List ℝ) (x : ℝ)
    (h : ¬ (a :: rest).all (fun m => m == 0)) :
    Audit.A8487.H (a :: rest) x = ∫ y in (0 : ℝ)..x, Audit.A8487.Hf a y * Audit.A8487.H rest y := by
  simp [Audit.A8487.H, h]

-- The one-letter zero word is the logarithm.
lemma H_zero_word (y : ℝ) : Audit.A8487.H [0] y = Real.log y := by
  simp [Audit.A8487.H]

-- The one-letter word [-1] at a nonnegative point.
lemma H_neg_one_word {t : ℝ} (ht : 0 ≤ t) : Audit.A8487.H [-1] t = Real.log (t + 1) := by
  rw [H_cons (-1) [] t (by simp)]
  have hcongr : (∫ y in (0 : ℝ)..t, Audit.A8487.Hf (-1) y * Audit.A8487.H [] y)
      = ∫ y in (0 : ℝ)..t, 1 / (1 + y) := by
    apply intervalIntegral.integral_congr
    intro y _
    simp [Audit.A8487.Hf, Audit.A8487.H]
  rw [hcongr]
  have hIcc : Set.uIcc (0 : ℝ) t = Set.Icc 0 t := Set.uIcc_of_le ht
  have hF : ∀ y : ℝ, 0 ≤ y → HasDerivAt (fun s => Real.log (s + 1)) (1 / (1 + y)) y := by
    intro y hy
    have hy1 : y + 1 ≠ 0 := ne_of_gt (by linarith)
    have hlog : HasDerivAt (fun s => Real.log (s + 1)) (1 / (y + 1)) y :=
      ((hasDerivAt_id y).add_const 1).log hy1
    convert hlog using 1
    rw [add_comm]
  have hint : IntervalIntegrable (fun y : ℝ => 1 / (1 + y)) MeasureTheory.volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [hIcc]
    apply ContinuousOn.div continuous_const.continuousOn
    · exact (continuous_const.add continuous_id).continuousOn
    · intro y hy
      exact ne_of_gt (by have h0 := hy.1; show (0 : ℝ) < 1 + y; linarith)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.log (s + 1)) (f' := fun y => 1 / (1 + y)) (a := 0) (b := t)
    (fun y hy => hF y (by rw [hIcc] at hy; exact hy.1)) hint
  rw [hftc]
  simp

-- H_[1,0] as a single integral.
lemma H_one_zero_eq (y : ℝ) :
    Audit.A8487.H [1, 0] y = ∫ t in (0 : ℝ)..y, logDivOneSub t := by
  rw [H_cons 1 [0] y (by simp)]
  apply intervalIntegral.integral_congr
  intro t _
  show Audit.A8487.Hf 1 t * Audit.A8487.H [0] t = logDivOneSub t
  rw [H_zero_word]
  simp only [Audit.A8487.Hf, logDivOneSub]
  norm_num
  ring

-- H_[0,-1] as a single integral, at a nonnegative point.
lemma H_zero_neg_one_eq {u : ℝ} (hu : 0 ≤ u) :
    Audit.A8487.H [0, -1] u = ∫ t in (0 : ℝ)..u, logOneAddDiv t := by
  rw [H_cons 0 [-1] u (by simp)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hu] at ht
  show Audit.A8487.Hf 0 t * Audit.A8487.H [-1] t = logOneAddDiv t
  rw [H_neg_one_word ht.1]
  simp only [Audit.A8487.Hf, logOneAddDiv, ite_true]
  rw [add_comm t 1]
  ring

-- H_[1] at 1/2 as a single integral.
lemma H_one_half_eq :
    Audit.A8487.H [1] (1 / 2 : ℝ) = ∫ u in (0 : ℝ)..(1 / 2), 1 / (1 - u) := by
  rw [H_cons 1 [] (1 / 2) (by simp)]
  apply intervalIntegral.integral_congr
  intro u _
  show Audit.A8487.Hf 1 u * Audit.A8487.H [] u = 1 / (1 - u)
  simp [Audit.A8487.Hf, Audit.A8487.H]

-- H_[2,1,0] as a single integral over H_[1,0].
lemma H_two_one_zero_eq (z : ℝ) :
    Audit.A8487.H [2, 1, 0] z = ∫ y in (0 : ℝ)..z, (1 / (2 - y)) * Audit.A8487.H [1, 0] y := by
  rw [H_cons 2 [1, 0] z (by simp)]
  apply intervalIntegral.integral_congr
  intro y _
  show Audit.A8487.Hf 2 y * Audit.A8487.H [1, 0] y = (1 / (2 - y)) * Audit.A8487.H [1, 0] y
  simp only [Audit.A8487.Hf]
  norm_num

-- H_[1,0,-1] at 1/2 as a single integral over H_[0,-1].
lemma H_one_zero_neg_one_eq :
    Audit.A8487.H [1, 0, -1] (1 / 2 : ℝ)
      = ∫ u in (0 : ℝ)..(1 / 2), (1 / (1 - u)) * Audit.A8487.H [0, -1] u := by
  rw [H_cons 1 [0, -1] (1 / 2) (by simp)]
  apply intervalIntegral.integral_congr
  intro u _
  show Audit.A8487.Hf 1 u * Audit.A8487.H [0, -1] u = (1 / (1 - u)) * Audit.A8487.H [0, -1] u
  simp only [Audit.A8487.Hf]
  norm_num

-- On [1/2, 3/2], |log t| is at most 2|1-t|.
lemma abs_log_le {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 3 / 2) :
    |Real.log t| ≤ 2 * |1 - t| := by
  have ht0 : (0 : ℝ) < t := by linarith
  rcases le_total t 1 with ht | ht
  · have h1 : Real.log t ≤ 0 := Real.log_nonpos ht0.le ht
    have h2 : -Real.log t ≤ 2 * (1 - t) := by
      have h3 : Real.log t⁻¹ ≤ t⁻¹ - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_inv] at h3
      have h4 : t⁻¹ - 1 = (1 - t) / t := by field_simp
      rw [h4] at h3
      have h5 : (1 - t) / t ≤ 2 * (1 - t) := by
        rw [div_le_iff₀ ht0]
        nlinarith [ht, ht1]
      linarith
    rw [abs_of_nonpos h1, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
    linarith
  · have h1 : 0 ≤ Real.log t := Real.log_nonneg ht
    have h2 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    rw [abs_of_nonneg h1, abs_of_nonpos (by linarith : (1 : ℝ) - t ≤ 0)]
    linarith

-- Domination bound for (log t)/(1-t) on (0, 3/2).
lemma abs_logDivOneSub_le {t : ℝ} (ht0 : 0 < t) (ht2 : t < 3 / 2) :
    ‖logDivOneSub t‖ ≤ 2 * |Real.log t| + 2 := by
  rw [Real.norm_eq_abs]
  show |Real.log t / (1 - t)| ≤ 2 * |Real.log t| + 2
  rcases le_total t (1 / 2) with ht | ht
  · have hpos : (0 : ℝ) < 1 - t := by linarith
    rw [abs_div, abs_of_pos hpos]
    have h1 : |Real.log t| / (1 - t) ≤ |Real.log t| / (1 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by linarith)
    have h2 : |Real.log t| / (1 / 2 : ℝ) = 2 * |Real.log t| := by ring
    linarith [abs_nonneg (Real.log t)]
  · rcases eq_or_ne t 1 with rfl | ht1
    · simp [Real.log_one]
    · have hne : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
      have h1 : |Real.log t| ≤ 2 * |1 - t| := abs_log_le ht ht2.le
      rw [abs_div]
      have h2 : |Real.log t| / |1 - t| ≤ 2 := by
        rw [div_le_iff₀ (abs_pos.mpr hne)]
        linarith
      linarith [abs_nonneg (Real.log t)]

-- (log t)/(1-t) is integrable on [0, 3/2].
lemma intervalIntegrable_logDivOneSub :
    IntervalIntegrable logDivOneSub MeasureTheory.volume 0 (3 / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hdom_int : IntervalIntegrable (fun t => 2 * |Real.log t| + 2)
      MeasureTheory.volume 0 (3 / 2) := by
    apply IntervalIntegrable.add
    · exact intervalIntegral.intervalIntegrable_log'.abs.const_mul 2
    · exact intervalIntegrable_const
  have hdom : MeasureTheory.IntegrableOn (fun t => 2 * |Real.log t| + 2)
      (Set.Ioo 0 (3 / 2)) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp
      hdom_int
  have hmeas : MeasureTheory.AEStronglyMeasurable logDivOneSub
      (MeasureTheory.volume.restrict (Set.Ioo 0 (3 / 2))) := by
    apply Measurable.aestronglyMeasurable
    show Measurable (fun t => Real.log t / (1 - t))
    exact Real.measurable_log.div (measurable_const.sub measurable_id)
  have hbound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 (3 / 2))),
      ‖logDivOneSub t‖ ≤ 2 * |Real.log t| + 2 := by
    apply (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono
    intro t ht
    exact abs_logDivOneSub_le ht.1 ht.2
  exact MeasureTheory.Integrable.mono' hdom hmeas hbound

-- Integrability of (log t)/(1-t) on subintervals of [0, 3/2].
lemma intervalIntegrable_logDivOneSub_mono {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 3 / 2) (hab : a ≤ b) :
    IntervalIntegrable logDivOneSub MeasureTheory.volume a b := by
  apply intervalIntegrable_logDivOneSub.mono_set
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  exact Set.Icc_subset_Icc ha hb

-- Domination bound for (log (1+t))/t on (0, 1/2).
lemma abs_logOneAddDiv_le {t : ℝ} (ht0 : 0 < t) :
    ‖logOneAddDiv t‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  show |Real.log (1 + t) / t| ≤ 1
  have hlog0 : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (1 + t) ≤ t := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + t by linarith)
    linarith
  rw [abs_div, abs_of_nonneg hlog0, abs_of_pos ht0]
  exact (div_le_one ht0).mpr hlog1

-- (log (1+t))/t is integrable on [0, 1/2].
lemma intervalIntegrable_logOneAddDiv :
    IntervalIntegrable logOneAddDiv MeasureTheory.volume 0 (1 / 2) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hdom : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ))
      (Set.Ioo 0 (1 / 2)) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp
      (intervalIntegrable_const (c := (1 : ℝ)))
  have hmeas : MeasureTheory.AEStronglyMeasurable logOneAddDiv
      (MeasureTheory.volume.restrict (Set.Ioo 0 (1 / 2))) := by
    apply Measurable.aestronglyMeasurable
    show Measurable (fun t => Real.log (1 + t) / t)
    exact (Real.measurable_log.comp (measurable_const.add measurable_id)).div
      measurable_id
  have hbound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Ioo 0 (1 / 2))),
      ‖logOneAddDiv t‖ ≤ 1 := by
    apply (MeasureTheory.ae_restrict_mem measurableSet_Ioo).mono
    intro t ht
    exact abs_logOneAddDiv_le ht.1
  exact MeasureTheory.Integrable.mono' hdom hmeas hbound

-- Integrability of (log (1+t))/t on subintervals of [0, 1/2].
lemma intervalIntegrable_logOneAddDiv_mono {a b : ℝ} (ha : 0 ≤ a)
    (hb : b ≤ 1 / 2) (hab : a ≤ b) :
    IntervalIntegrable logOneAddDiv MeasureTheory.volume a b := by
  apply intervalIntegrable_logOneAddDiv.mono_set
  rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact Set.Icc_subset_Icc ha hb

-- H_[1,0] is continuous on [0, 3/2], as the primitive of an integrable function.
lemma continuousOn_H_one_zero :
    ContinuousOn (fun y => Audit.A8487.H [1, 0] y) (Set.Icc 0 (3 / 2)) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (f := logDivOneSub) (μ := MeasureTheory.volume) (b₁ := 0) (b₂ := 3 / 2)
    intervalIntegrable_logDivOneSub (a := 0)
    (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]; exact ⟨le_rfl, by norm_num⟩)
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hprim
  apply hprim.congr
  intro y _
  exact H_one_zero_eq y

-- H_[0,-1] is continuous on [0, 1/2], as the primitive of an integrable function.
lemma continuousOn_H_zero_neg_one :
    ContinuousOn (fun u => Audit.A8487.H [0, -1] u) (Set.Icc 0 (1 / 2)) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (f := logOneAddDiv) (μ := MeasureTheory.volume) (b₁ := 0) (b₂ := 1 / 2)
    intervalIntegrable_logOneAddDiv (a := 0)
    (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact ⟨le_rfl, by norm_num⟩)
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hprim
  apply hprim.congr
  intro u hu
  exact H_zero_neg_one_eq hu.1

-- The exceptional identity for the tail [1,0], at u in [0, 1/2]:
-- H_[1,0](u+1) = H_[1,0](1) - H_[0,-1](u).
lemma H_one_zero_add_one {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Audit.A8487.H [1, 0] (u + 1) = Audit.A8487.H [1, 0] 1 - Audit.A8487.H [0, -1] u := by
  have hsplit : (∫ t in (0 : ℝ)..(u + 1), logDivOneSub t)
      = (∫ t in (0 : ℝ)..(1 : ℝ), logDivOneSub t)
        + ∫ t in (1 : ℝ)..(u + 1), logDivOneSub t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_logDivOneSub_mono le_rfl (by norm_num) (by norm_num))
      (intervalIntegrable_logDivOneSub_mono (by norm_num) (by linarith)
        (by linarith))).symm
  have hshift : (∫ t in (1 : ℝ)..(u + 1), logDivOneSub t)
      = ∫ s in (0 : ℝ)..u, -logOneAddDiv s := by
    have h := intervalIntegral.integral_comp_add_right logDivOneSub (1 : ℝ)
      (a := 0) (b := u)
    simp only [zero_add] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro s _
    show logDivOneSub (s + 1) = -logOneAddDiv s
    simp only [logDivOneSub, logOneAddDiv]
    have h1 : (1 : ℝ) - (s + 1) = -s := by ring
    rw [h1, add_comm s 1, div_neg]
  rw [H_one_zero_eq (u + 1), hsplit, hshift, intervalIntegral.integral_neg,
    ← H_one_zero_eq 1, ← H_zero_neg_one_eq hu0]
  ring

-- The outer integrand for H_[2,1,0] is continuous on [0, 3/2].
lemma continuousOn_outer_two :
    ContinuousOn (fun y => (1 / (2 - y)) * Audit.A8487.H [1, 0] y) (Set.Icc 0 (3 / 2)) := by
  apply ContinuousOn.mul _ continuousOn_H_one_zero
  apply ContinuousOn.div continuous_const.continuousOn
  · exact (continuous_const.sub continuous_id).continuousOn
  · intro y hy
    exact ne_of_gt (by have h2 := hy.2; show (0 : ℝ) < 2 - y; linarith)

-- The corrected identity at [2,1,0], x = 1/2, with the minus sign.
lemma corrected_identity :
    Audit.A8487.H [2, 1, 0] (3 / 2 : ℝ)
      = Audit.A8487.H [2, 1, 0] 1 + Audit.A8487.H [1] (1 / 2 : ℝ) * Audit.A8487.H [1, 0] 1
        - Audit.A8487.H [1, 0, -1] (1 / 2 : ℝ) := by
  have hint01 : IntervalIntegrable (fun y => (1 / (2 - y)) * Audit.A8487.H [1, 0] y)
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact continuousOn_outer_two.mono (Set.Icc_subset_Icc le_rfl (by norm_num))
  have hint1 : IntervalIntegrable (fun y => (1 / (2 - y)) * Audit.A8487.H [1, 0] y)
      MeasureTheory.volume 1 (3 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3 / 2)]
    exact continuousOn_outer_two.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hsplit : (∫ y in (0 : ℝ)..(3 / 2 : ℝ), (1 / (2 - y)) * Audit.A8487.H [1, 0] y)
      = (∫ y in (0 : ℝ)..(1 : ℝ), (1 / (2 - y)) * Audit.A8487.H [1, 0] y)
        + ∫ y in (1 : ℝ)..(3 / 2 : ℝ), (1 / (2 - y)) * Audit.A8487.H [1, 0] y :=
    (intervalIntegral.integral_add_adjacent_intervals hint01 hint1).symm
  have hshift : (∫ y in (1 : ℝ)..(3 / 2 : ℝ), (1 / (2 - y)) * Audit.A8487.H [1, 0] y)
      = ∫ u in (0 : ℝ)..(1 / 2),
          (1 / (1 - u)) * Audit.A8487.H [1, 0] 1 - (1 / (1 - u)) * Audit.A8487.H [0, -1] u := by
    have h := intervalIntegral.integral_comp_add_right
      (fun y => (1 / (2 - y)) * Audit.A8487.H [1, 0] y) (1 : ℝ) (a := 0) (b := 1 / 2)
    have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    rw [h32] at h
    simp only [zero_add] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    show (1 / (2 - (u + 1))) * Audit.A8487.H [1, 0] (u + 1)
      = (1 / (1 - u)) * Audit.A8487.H [1, 0] 1 - (1 / (1 - u)) * Audit.A8487.H [0, -1] u
    have h1 : (2 : ℝ) - (u + 1) = 1 - u := by ring
    rw [h1, H_one_zero_add_one hu.1 hu.2]
    ring
  have hintA : IntervalIntegrable (fun u => (1 / (1 - u)) * Audit.A8487.H [1, 0] 1)
      MeasureTheory.volume 0 (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    apply ContinuousOn.mul _ continuous_const.continuousOn
    apply ContinuousOn.div continuous_const.continuousOn
    · exact (continuous_const.sub continuous_id).continuousOn
    · intro u hu
      exact ne_of_gt (by have h2 := hu.2; show (0 : ℝ) < 1 - u; linarith)
  have hintB : IntervalIntegrable (fun u => (1 / (1 - u)) * Audit.A8487.H [0, -1] u)
      MeasureTheory.volume 0 (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    apply ContinuousOn.mul _ continuousOn_H_zero_neg_one
    apply ContinuousOn.div continuous_const.continuousOn
    · exact (continuous_const.sub continuous_id).continuousOn
    · intro u hu
      exact ne_of_gt (by have h2 := hu.2; show (0 : ℝ) < 1 - u; linarith)
  rw [H_two_one_zero_eq (3 / 2), hsplit, hshift,
    intervalIntegral.integral_sub hintA hintB,
    intervalIntegral.integral_mul_const, ← H_one_half_eq,
    ← H_two_one_zero_eq 1, ← H_one_zero_neg_one_eq]
  ring

-- The integrand of H_[0,-1] is nonnegative at nonnegative points.
lemma logOneAddDiv_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ logOneAddDiv t := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · simp [logOneAddDiv]
  · show 0 ≤ Real.log (1 + t) / t
    exact div_nonneg (Real.log_nonneg (by linarith)) ht

-- H_[0,-1] is nonnegative at nonnegative points.
lemma H_zero_neg_one_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ Audit.A8487.H [0, -1] u := by
  rw [H_zero_neg_one_eq hu]
  exact intervalIntegral.integral_nonneg hu
    (fun t ht => logOneAddDiv_nonneg ht.1)

-- A concrete lower bound for H_[0,-1] on [1/4, 1/2].
lemma H_zero_neg_one_lower {u : ℝ} (hu1 : 1 / 4 ≤ u) (hu2 : u ≤ 1 / 2) :
    1 / 50 ≤ Audit.A8487.H [0, -1] u := by
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hIcc : Set.uIcc (0 : ℝ) u = Set.Icc 0 u := Set.uIcc_of_le hu0
  have hcont : ContinuousOn (fun t => Real.log (1 + t) / (1 + t)) (Set.Icc 0 u) := by
    apply ContinuousOn.div
    · exact ((continuous_const.add continuous_id).continuousOn).log
        (fun t ht => ne_of_gt (by have h0 := ht.1; show (0 : ℝ) < 1 + t; linarith))
    · exact (continuous_const.add continuous_id).continuousOn
    · intro t ht
      exact ne_of_gt (by have h0 := ht.1; show (0 : ℝ) < 1 + t; linarith)
  have hintL : IntervalIntegrable (fun t => Real.log (1 + t) / (1 + t))
      MeasureTheory.volume 0 u := by
    apply ContinuousOn.intervalIntegrable
    rw [hIcc]
    exact hcont
  have hcmp : (∫ t in (0 : ℝ)..u, Real.log (1 + t) / (1 + t))
      ≤ ∫ t in (0 : ℝ)..u, logOneAddDiv t := by
    apply intervalIntegral.integral_mono_on hu0 hintL
      (intervalIntegrable_logOneAddDiv_mono le_rfl hu2 hu0)
    intro t ht
    show Real.log (1 + t) / (1 + t) ≤ logOneAddDiv t
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp [logOneAddDiv]
    · show Real.log (1 + t) / (1 + t) ≤ Real.log (1 + t) / t
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) ht0
        (by linarith)
  have hF : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun s => Real.log (1 + s) ^ 2 / 2)
      (Real.log (1 + t) / (1 + t)) t := by
    intro t ht
    have ht1 : (1 : ℝ) + t ≠ 0 := ne_of_gt (by linarith)
    have hlog : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log ht1
    have hpow := (hlog.pow 2).div_const 2
    convert hpow using 1
    field_simp
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => Real.log (1 + s) ^ 2 / 2)
    (f' := fun t => Real.log (1 + t) / (1 + t)) (a := 0) (b := u)
    (fun t ht => hF t (by rw [hIcc] at ht; exact ht.1)) hintL
  have hlog54 : (1 : ℝ) / 5 ≤ Real.log (1 + u) := by
    have h1 : Real.log (5 / 4 : ℝ) ≤ Real.log (1 + u) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (4 / 5 : ℝ) ≤ 4 / 5 - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    have h3 : Real.log (5 / 4 : ℝ) = -Real.log (4 / 5) := by
      rw [← Real.log_inv]
      norm_num
    linarith
  have hlog0 : (0 : ℝ) ≤ Real.log (1 + u) := by linarith
  rw [H_zero_neg_one_eq hu0]
  have h4 : (1 : ℝ) / 50 ≤ Real.log (1 + u) ^ 2 / 2 := by nlinarith
  rw [hftc] at hcmp
  simp at hcmp
  linarith

-- Positivity of H_[1,0,-1](1/2).
lemma H_one_zero_neg_one_pos : 0 < Audit.A8487.H [1, 0, -1] (1 / 2 : ℝ) := by
  have hcontB : ContinuousOn (fun u => (1 / (1 - u)) * Audit.A8487.H [0, -1] u)
      (Set.Icc 0 (1 / 2)) := by
    apply ContinuousOn.mul _ continuousOn_H_zero_neg_one
    apply ContinuousOn.div continuous_const.continuousOn
    · exact (continuous_const.sub continuous_id).continuousOn
    · intro u hu
      exact ne_of_gt (by have h2 := hu.2; show (0 : ℝ) < 1 - u; linarith)
  have hintB : ∀ a b : ℝ, 0 ≤ a → b ≤ 1 / 2 → a ≤ b →
      IntervalIntegrable (fun u => (1 / (1 - u)) * Audit.A8487.H [0, -1] u)
        MeasureTheory.volume a b := by
    intro a b ha hb hab
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hcontB.mono (Set.Icc_subset_Icc ha hb)
  have hsplit : (∫ u in (0 : ℝ)..(1 / 2 : ℝ), (1 / (1 - u)) * Audit.A8487.H [0, -1] u)
      = (∫ u in (0 : ℝ)..(1 / 4 : ℝ), (1 / (1 - u)) * Audit.A8487.H [0, -1] u)
        + ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 / (1 - u)) * Audit.A8487.H [0, -1] u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hintB 0 (1 / 4) le_rfl (by norm_num) (by norm_num))
      (hintB (1 / 4) (1 / 2) (by norm_num) le_rfl (by norm_num))).symm
  have hfirst : 0 ≤ ∫ u in (0 : ℝ)..(1 / 4 : ℝ), (1 / (1 - u)) * Audit.A8487.H [0, -1] u := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro u hu
    apply mul_nonneg _ (H_zero_neg_one_nonneg hu.1)
    apply div_nonneg (by norm_num)
    have h2 := hu.2
    linarith
  have hsecond : (1 : ℝ) / 200
      ≤ ∫ u in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 / (1 - u)) * Audit.A8487.H [0, -1] u := by
    have hconst : (∫ _u in (1 / 4 : ℝ)..(1 / 2 : ℝ), (1 : ℝ) / 50) = 1 / 200 := by
      rw [intervalIntegral.integral_const]
      simp
      norm_num
    rw [← hconst]
    apply intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hintB (1 / 4) (1 / 2) (by norm_num) le_rfl (by norm_num))
    intro u hu
    show (1 : ℝ) / 50 ≤ (1 / (1 - u)) * Audit.A8487.H [0, -1] u
    have h1 : (1 : ℝ) ≤ 1 / (1 - u) := by
      rw [le_div_iff₀ (by have h2 := hu.2; linarith : (0 : ℝ) < 1 - u)]
      have h2 := hu.1
      linarith
    have h2 : (1 : ℝ) / 50 ≤ Audit.A8487.H [0, -1] u := H_zero_neg_one_lower hu.1 hu.2
    calc (1 : ℝ) / 50 = 1 * (1 / 50) := by ring
      _ ≤ (1 / (1 - u)) * Audit.A8487.H [0, -1] u :=
          mul_le_mul h1 h2 (by norm_num) (by linarith)
  rw [H_one_zero_neg_one_eq, hsplit]
  linarith

-- The tightened domain does accept [2,1,0] at 3/2, via clause 3.
lemma HDefinedT_two_one_zero : Audit.A8487.HDefinedT [2, 1, 0] ((1 / 2 : ℝ) + 1) := by
  refine ⟨by norm_num, Or.inr (Or.inr ⟨[2], [0], by rfl, by simp, by simp, ?_⟩)⟩
  · show ENNReal.ofReal ((1 / 2 : ℝ) + 1) < Audit.A8487.q [2]
    have h32 : ((1 / 2 : ℝ) + 1) = 3 / 2 := by norm_num
    rw [h32]
    have hq : Audit.A8487.q [2] = ENNReal.ofReal 2 := by simp [Audit.A8487.q]
    rw [hq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)

-- [2,1,0] is not the exceptional word.
lemma not_is10s'_two_one_zero : ¬ Audit.A8487.is10s' [2, 1, 0] := by
  intro h
  obtain ⟨-, heq⟩ := h
  simp at heq

-- The entries of [2,1,0] avoid (0,1).
lemma mem_two_one_zero (a : ℝ) (ha : a ∈ [2, 1, 0]) : a ∉ Set.Ioo 0 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> intro h <;> simp [Set.mem_Ioo] at h

-- The sum in Audit.A8487.claim_3 at [2,1,0], x = 1/2, expanded.
lemma sum_two_one_zero :
    (Finset.range 3).sum (fun j =>
        Audit.A8487.H ((([2, 1, 0] : List ℝ).take j).map (fun a => a - 1)) (1 / 2 : ℝ)
          * Audit.A8487.H (([2, 1, 0] : List ℝ).drop j) 1)
      + Audit.A8487.H (([2, 1, 0] : List ℝ).map (fun a => a - 1)) (1 / 2 : ℝ)
    = Audit.A8487.H [2, 1, 0] 1 + Audit.A8487.H [1] (1 / 2 : ℝ) * Audit.A8487.H [1, 0] 1 + Audit.A8487.H [1, 0, -1] (1 / 2 : ℝ) := by
  have e0 : (([2, 1, 0] : List ℝ).take 0).map (fun a => a - 1) = [] := rfl
  have e1 : (([2, 1, 0] : List ℝ).take 1).map (fun a => a - 1) = [1] := by
    show [(2 : ℝ) - 1] = [1]
    norm_num
  have e2 : (([2, 1, 0] : List ℝ).take 2).map (fun a => a - 1) = [1, 0] := by
    show [(2 : ℝ) - 1, (1 : ℝ) - 1] = [1, 0]
    norm_num
  have d0 : ([2, 1, 0] : List ℝ).drop 0 = [2, 1, 0] := rfl
  have d1 : ([2, 1, 0] : List ℝ).drop 1 = [1, 0] := rfl
  have d2 : ([2, 1, 0] : List ℝ).drop 2 = [0] := rfl
  have emap : ([2, 1, 0] : List ℝ).map (fun a => a - 1) = [1, 0, -1] := by
    show [(2 : ℝ) - 1, (1 : ℝ) - 1, (0 : ℝ) - 1] = [1, 0, -1]
    norm_num
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, e0, e1, e2, d0, d1, d2, emap]
  have h0 : Audit.A8487.H [(0 : ℝ)] (1 : ℝ) = 0 := by simp [Audit.A8487.H]
  rw [h0, mul_zero, add_zero]
  simp [Audit.A8487.H]

-- If Audit.A8487.claim_3 held, it would force the false equation at [2,1,0], x = 1/2.
lemma false_eq_of_claim_3 (h : Audit.A8487.claim_3) :
    Audit.A8487.H [2, 1, 0] ((1 / 2 : ℝ) + 1)
      = Audit.A8487.H [2, 1, 0] 1 + Audit.A8487.H [1] (1 / 2 : ℝ) * Audit.A8487.H [1, 0] 1
        + Audit.A8487.H [1, 0, -1] (1 / 2 : ℝ) := by
  obtain ⟨h1, -⟩ := h [2, 1, 0] (1 / 2) (by norm_num) mem_two_one_zero
    (by norm_num) HDefinedT_two_one_zero
  have heq := h1 not_is10s'_two_one_zero
  have hsum' : (Finset.range [2, 1, 0].length).sum (fun j =>
        Audit.A8487.H ((([2, 1, 0] : List ℝ).take j).map (fun a => a - 1)) (1 / 2 : ℝ)
          * Audit.A8487.H (([2, 1, 0] : List ℝ).drop j) 1)
      + Audit.A8487.H (([2, 1, 0] : List ℝ).map (fun a => a - 1)) (1 / 2 : ℝ)
    = Audit.A8487.H [2, 1, 0] 1 + Audit.A8487.H [1] (1 / 2 : ℝ) * Audit.A8487.H [1, 0] 1
      + Audit.A8487.H [1, 0, -1] (1 / 2 : ℝ) := sum_two_one_zero
  exact heq.trans hsum'

-- The re-formalised Lemma 3.1 is false: at [2,1,0], x = 1/2 the two
-- identities differ by twice the positive quantity H_[1,0,-1](1/2).
theorem refute_claim_3 : ¬ Audit.A8487.claim_3 := by
  intro h
  have hfalse := false_eq_of_claim_3 h
  have h32 : ((1 / 2 : ℝ) + 1) = 3 / 2 := by norm_num
  rw [h32] at hfalse
  have hpos := H_one_zero_neg_one_pos
  linarith [corrected_identity]

end Sub.S9289
