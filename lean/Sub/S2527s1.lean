import Mathlib
import Audit.A2527
import Audit.A2527s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2527s1

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2527.claim_1 ↔ Audit.A2527s1.claim_1 := by
  let MatchesPS (f : ℝ → ℝ) (s : PowerSeries ℝ) : Prop :=
    AnalyticAt ℝ f 0 ∧ ∀ n, iteratedDeriv n f 0 = Audit.A2527.eg s n
  have mps_of_fps : ∀ {f : ℝ → ℝ} {s : PowerSeries ℝ},
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff n s)) 0 →
      MatchesPS f s := by
    intro f s hp
    refine ⟨hp.analyticAt, fun n => ?_⟩
    have h1 := hp.analyticAt.hasFPowerSeriesAt
    have h2 := hp.eq_formalMultilinearSeries h1
    rw [FormalMultilinearSeries.ofScalars_series_eq_iff] at h2
    have h3 : PowerSeries.coeff n s = iteratedDeriv n f 0 / (n.factorial : ℝ) := congrFun h2 n
    unfold Audit.A2527.eg
    rw [h3, mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]
  have mps_to_fps : ∀ {f : ℝ → ℝ} {s : PowerSeries ℝ},
      MatchesPS f s →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff n s)) 0 := by
    intro f s hf
    have h1 := hf.1.hasFPowerSeriesAt
    have h2 : (fun n => PowerSeries.coeff n s) = (fun n => iteratedDeriv n f 0 / (n.factorial : ℝ)) := by
      ext n
      rw [hf.2 n]
      unfold Audit.A2527.eg
      field_simp [Nat.factorial_ne_zero n]
    rw [h2]
    exact h1
  have mps_congr : ∀ {f g : ℝ → ℝ} {s : PowerSeries ℝ},
      MatchesPS f s → Filter.EventuallyEq (nhds 0) f g → MatchesPS g s := by
    intro f g s hf hfg
    exact ⟨hf.1.congr hfg, fun n => by rw [← hfg.iteratedDeriv_eq n, hf.2 n]⟩
  have mps_const : ∀ (c : ℝ), MatchesPS (fun _ => c) (PowerSeries.C c) := by
    intro c
    refine ⟨analyticAt_const, fun n => ?_⟩
    cases n with
    | zero => simp [Audit.A2527.eg]
    | succ n => simp [Audit.A2527.eg, iteratedDeriv_const]
  have mps_sub : ∀ {f g : ℝ → ℝ} {s t : PowerSeries ℝ},
      MatchesPS f s → MatchesPS g t → MatchesPS (fun x => f x - g x) (s - t) := by
    intro f g s t hf hg
    have hfps := (mps_to_fps hf).sub (mps_to_fps hg)
    rw [← FormalMultilinearSeries.ofScalars_sub] at hfps
    refine mps_of_fps ?_
    convert hfps using 2
    ext n
    simp
  have mps_mul : ∀ {f g : ℝ → ℝ} {s t : PowerSeries ℝ},
      MatchesPS f s → MatchesPS g t → MatchesPS (fun x => f x * g x) (s * t) := by
    intro f g s t hf hg
    refine ⟨hf.1.mul hg.1, fun n => ?_⟩
    have hcf : ContDiffAt ℝ n f 0 := hf.1.contDiffAt.of_le le_top
    have hcg : ContDiffAt ℝ n g 0 := hg.1.contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_mul hcf hcg, Audit.A2527.mulEG]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hf.2 m, hg.2 (n - m)]
    ring
  have mps_pow : ∀ {f : ℝ → ℝ} {s : PowerSeries ℝ} (k : ℕ),
      MatchesPS f s → MatchesPS (fun x => f x ^ k) (s ^ k) := by
    intro f s k hf
    induction k with
    | zero =>
        simpa [pow_zero] using mps_const 1
    | succ k ih =>
        simpa [pow_succ] using mps_mul ih hf
  have mps_inv : ∀ {f : ℝ → ℝ} {s : PowerSeries ℝ},
      MatchesPS f s → f 0 ≠ 0 → MatchesPS (fun x => (f x)⁻¹) s⁻¹ := by
    intro f s hf hf0
    have hA : AnalyticAt ℝ (fun x => (f x)⁻¹) 0 := hf.1.inv hf0
    let g_ps : PowerSeries ℝ := PowerSeries.mk (fun n => iteratedDeriv n (fun x => (f x)⁻¹) 0 / (n.factorial : ℝ))
    have hg : MatchesPS (fun x => (f x)⁻¹) g_ps := by
      refine ⟨hA, fun n => ?_⟩
      unfold Audit.A2527.eg
      rw [PowerSeries.coeff_mk, mul_div_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero n)]
    have hfg : MatchesPS (fun x => f x * (f x)⁻¹) (s * g_ps) := mps_mul hf hg
    have hev : Filter.EventuallyEq (nhds 0) (fun x => f x * (f x)⁻¹) (fun _ => (1 : ℝ)) := by
      filter_upwards [hf.1.continuousAt.eventually_ne hf0] with x hx
      exact mul_inv_cancel₀ hx
    have h1 : MatchesPS (fun _ => (1 : ℝ)) (s * g_ps) := mps_congr hfg hev
    have hcoef : s * g_ps = 1 := by
      ext n
      have he : Audit.A2527.eg (s * g_ps) n = Audit.A2527.eg 1 n := by
        rw [← h1.2 n, ← map_one PowerSeries.C, ← (mps_const 1).2 n]
      unfold Audit.A2527.eg at he
      exact mul_left_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero n) he
    have hs0 : PowerSeries.constantCoeff s ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have h0 := hf.2 0
      simp only [iteratedDeriv_zero, Audit.A2527.eg, Nat.factorial_zero, Nat.cast_one, one_mul] at h0
      rw [← h0]
      exact hf0
    have hunit : IsUnit s := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hs0)
    have hgs : g_ps = s⁻¹ := by
      apply hunit.mul_left_cancel
      rw [hcoef, PowerSeries.mul_inv_cancel s hs0]
    rw [← hgs]
    exact hg
  have mps_dslope : ∀ {f : ℝ → ℝ} {s : PowerSeries ℝ},
      MatchesPS f s → MatchesPS (dslope f 0) (Audit.A2527.dropX s) := by
    intro f s hf
    have hd := (mps_to_fps hf).dslope_fslope
    have heq : (FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff n s)).fslope =
        FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff n (Audit.A2527.dropX s)) := by
      refine FormalMultilinearSeries.ext fun n => ContinuousMultilinearMap.ext fun v => ?_
      simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
        FormalMultilinearSeries.coeff_fslope, FormalMultilinearSeries.coeff_ofScalars]
      rw [Audit.A2527.dropX, PowerSeries.coeff_mk]
    rw [heq] at hd
    exact mps_of_fps hd
  have mps_binP : ∀ (x : ℝ), MatchesPS (fun t => (1 + t) ^ x) (Audit.A2527.binP x) := by
    intro x
    have h0 : HasFPowerSeriesAt (fun t : ℝ => (1 + t) ^ x) (binomialSeries ℝ x) 0 :=
      Real.one_add_rpow_hasFPowerSeriesAt_zero
    have heq : binomialSeries ℝ x =
        FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff n (Audit.A2527.binP x)) := by
      unfold binomialSeries
      congr 1
      ext n
      simp [Audit.A2527.binP, PowerSeries.binomialSeries_coeff]
    rw [heq] at h0
    exact mps_of_fps h0
  have mps_exp : ∀ (c : ℝ),
      MatchesPS (fun t => Real.exp (c * t)) (PowerSeries.rescale c (PowerSeries.exp ℝ)) := by
    intro c
    refine ⟨(analyticAt_const.mul analyticAt_id).rexp', fun n => ?_⟩
    rw [iteratedDeriv_exp_const_mul n c]
    simp only [mul_zero, Real.exp_zero, mul_one, Audit.A2527.eg, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, map_div₀, map_one, map_natCast]
    field_simp [Nat.factorial_ne_zero n]
  have hS : ∀ (n k : ℕ), Audit.A2527s1.stirlingSecondFun n k = Audit.A2527.conn (PowerSeries.exp ℝ - 1) n k := by
    intro n k
    have hexp1 : MatchesPS (fun t => Real.exp t) (PowerSeries.exp ℝ) := by
      have h1 := mps_exp 1
      have hr : PowerSeries.rescale (1 : ℝ) (PowerSeries.exp ℝ) = PowerSeries.exp ℝ := by
        ext m; simp
      rw [hr] at h1
      simpa [one_mul] using h1
    have hpow : MatchesPS (fun t => (Real.exp t - 1) ^ k) ((PowerSeries.exp ℝ - 1) ^ k) := by
      simpa [map_one] using mps_pow k (mps_sub hexp1 (mps_const 1))
    have hfun : (fun t : ℝ => (Real.exp t - 1) ^ k) =
        fun t => ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * Real.exp ((j : ℝ) * t) := by
      ext t
      rw [sub_eq_add_neg, add_pow, Finset.sum_congr rfl]
      intro j _
      rw [← Real.exp_nat_mul]
      ring
    have hder : iteratedDeriv n (fun t : ℝ => (Real.exp t - 1) ^ k) 0 =
        ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ) * (j : ℝ) ^ n := by
      rw [hfun, iteratedDeriv_fun_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
        simp
      · intro j _
        exact ((analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).rexp')).contDiffAt.of_le le_top)
    unfold Audit.A2527s1.stirlingSecondFun Audit.A2527.conn
    rw [← hder, hpow.2 n]
  have hBer : ∀ (n : ℕ) (x : ℝ), Audit.A2527s1.berStarCoeff n x = Audit.A2527.eg (Audit.A2527.bigStar x) n := by
    intro n x
    have hexp1 : MatchesPS (fun t => Real.exp t) (PowerSeries.exp ℝ) := by
      have h1 := mps_exp 1
      have hr : PowerSeries.rescale (1 : ℝ) (PowerSeries.exp ℝ) = PowerSeries.exp ℝ := by
        ext m; simp
      rw [hr] at h1
      simpa [one_mul] using h1
    let F : ℝ → ℝ := fun t => Real.exp t - Real.exp (-t)
    have hF : MatchesPS F (PowerSeries.exp ℝ - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)) := by
      have hneg := mps_exp (-1)
      simpa [F, neg_one_mul] using mps_sub hexp1 hneg
    let K := dslope F 0
    have hK : MatchesPS K (Audit.A2527.dropX (PowerSeries.exp ℝ - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ))) :=
      mps_dslope hF
    have hK0 : K 0 = 2 := by
      simp only [K, dslope_same]
      rw [← iteratedDeriv_one, hF.2 1]
      norm_num [Audit.A2527.eg, PowerSeries.coeff_exp, PowerSeries.coeff_rescale]
    have hKinv : MatchesPS (fun t => (K t)⁻¹)
        (Audit.A2527.dropX (PowerSeries.exp ℝ - PowerSeries.rescale (-1 : ℝ) (PowerSeries.exp ℝ)))⁻¹ :=
      mps_inv hK (by rw [hK0]; norm_num)
    have hProd : MatchesPS (fun t => (K t)⁻¹ * Real.exp (x * t)) (Audit.A2527.bigStar x) :=
      mps_mul hKinv (mps_exp x)
    have hEq : (fun t => (K t)⁻¹ * Real.exp (x * t)) =
        fun t => if t = 0 then Real.exp (x * t) / 2 else t / (Real.exp t - Real.exp (-t)) * Real.exp (x * t) := by
      ext t
      by_cases ht : t = 0
      · subst ht
        simp [hK0]
      · simp only [ht, ↓reduceIte]
        have hKt : K t = (Real.exp t - Real.exp (-t)) / t := by
          simp only [K, dslope_of_ne F ht, slope, vsub_eq_sub, sub_zero, smul_eq_mul, F]
          simp [div_eq_mul_inv, mul_comm]
        rw [hKt, inv_div]
    unfold Audit.A2527s1.berStarCoeff
    rw [← hEq, hProd.2 n]
  have hb : ∀ (n : ℕ) (lam x : ℝ) (r : ℕ), lam ≠ 0 →
      Audit.A2527s1.bCoeff n lam x r = Audit.A2527.eg (Audit.A2527.littleB lam x r) n := by
    intro n lam x r hlam
    let F : ℝ → ℝ := fun t => Audit.A2527s1.logLam lam (1 + t)
    have hF : MatchesPS F (Audit.A2527.logD lam) := by
      have h1 := mps_mul (mps_const lam⁻¹) (mps_sub (mps_binP lam) (mps_const 1))
      have heqF : (fun t => lam⁻¹ * ((1 + t) ^ lam - 1)) = F := by
        ext t
        simp [F, Audit.A2527s1.logLam, div_eq_mul_inv, mul_comm]
      rw [heqF] at h1
      simpa [Audit.A2527.logD] using h1
    let G := dslope F 0
    have hG : MatchesPS G (Audit.A2527.dropX (Audit.A2527.logD lam)) := mps_dslope hF
    have hG0 : G 0 = 1 := by
      simp only [G, dslope_same]
      rw [← iteratedDeriv_one, hF.2 1]
      unfold Audit.A2527.eg
      rw [Audit.A2527.logO lam hlam]
      norm_num
    have hGinv : MatchesPS (fun t => (G t)⁻¹) (Audit.A2527.uD lam) :=
      mps_inv hG (by rw [hG0]; exact one_ne_zero)
    have hProd : MatchesPS (fun t => (G t)⁻¹ ^ r * (1 + t) ^ x) (Audit.A2527.littleB lam x r) :=
      mps_mul (mps_pow r hGinv) (mps_binP x)
    have hEq : (fun t => (G t)⁻¹ ^ r * (1 + t) ^ x) =
        fun t => if t = 0 then (1 + t) ^ x else (t / Audit.A2527s1.logLam lam (1 + t)) ^ r * (1 + t) ^ x := by
      ext t
      by_cases ht : t = 0
      · subst ht
        simp [hG0]
      · simp only [ht, ↓reduceIte]
        have hF0 : F 0 = 0 := by simp [F, Audit.A2527s1.logLam]
        have hGt : G t = Audit.A2527s1.logLam lam (1 + t) / t := by
          simp only [G, dslope_of_ne F ht, slope, vsub_eq_sub, sub_zero, hF0, smul_eq_mul, F]
          rw [div_eq_mul_inv, mul_comm]
        rw [hGt, inv_div]
    unfold Audit.A2527s1.bCoeff
    rw [← hEq, hProd.2 n]
  have hbStar : ∀ (n : ℕ) (lam x : ℝ), lam ≠ 0 →
      Audit.A2527s1.bStarCoeff n lam x = Audit.A2527.eg (Audit.A2527.starB lam x 1) n := by
    intro n lam x hlam
    let F : ℝ → ℝ := fun t => Audit.A2527s1.logLam lam (1 + t)
    have hF : MatchesPS F (Audit.A2527.logD lam) := by
      have h1 := mps_mul (mps_const lam⁻¹) (mps_sub (mps_binP lam) (mps_const 1))
      have heqF : (fun t => lam⁻¹ * ((1 + t) ^ lam - 1)) = F := by
        ext t
        simp [F, Audit.A2527s1.logLam, div_eq_mul_inv, mul_comm]
      rw [heqF] at h1
      simpa [Audit.A2527.logD] using h1
    let G := dslope F 0
    have hG : MatchesPS G (Audit.A2527.dropX (Audit.A2527.logD lam)) := mps_dslope hF
    have hG0 : G 0 = 1 := by
      simp only [G, dslope_same]
      rw [← iteratedDeriv_one, hF.2 1]
      unfold Audit.A2527.eg
      rw [Audit.A2527.logO lam hlam]
      norm_num
    have hGinv : MatchesPS (fun t => (G t)⁻¹) (Audit.A2527.uD lam) :=
      mps_inv hG (by rw [hG0]; exact one_ne_zero)
    let H : ℝ → ℝ := fun t => (1 + t) ^ (1 : ℝ) - (1 + t) ^ (-1 : ℝ)
    have hH : MatchesPS H (Audit.A2527.binP 1 - Audit.A2527.binP (-1)) :=
      mps_sub (mps_binP 1) (mps_binP (-1))
    let J := dslope H 0
    have hJ : MatchesPS J (Audit.A2527.dropX (Audit.A2527.binP 1 - Audit.A2527.binP (-1))) :=
      mps_dslope hH
    have hJ0 : J 0 = 2 := by
      simp only [J, dslope_same]
      rw [← iteratedDeriv_one, hH.2 1]
      simp only [Audit.A2527.eg, Nat.factorial_one, Nat.cast_one, one_mul, map_sub,
        Audit.A2527.binP, PowerSeries.binomialSeries_coeff, smul_eq_mul]
      norm_num [Ring.choose]
    have hProd : MatchesPS (fun t => (J t * (G t)⁻¹) ^ 1 * (1 + t) ^ x) (Audit.A2527.starB lam x 1) := by
      simpa [Audit.A2527.starB, pow_one] using mps_mul (mps_pow 1 (mps_mul hJ hGinv)) (mps_binP x)
    have hev : Filter.EventuallyEq (nhds 0)
        (fun t => (J t * (G t)⁻¹) ^ 1 * (1 + t) ^ x)
        (fun t => if t = 0 then 2 * (1 + t) ^ x else (((1 + t) - (1 + t)⁻¹) / Audit.A2527s1.logLam lam (1 + t)) * (1 + t) ^ x) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht1
      change (-1 : ℝ) < t at ht1
      by_cases ht : t = 0
      · subst ht
        simp [hJ0, hG0]
      · simp only [ht, ↓reduceIte]
        have hy : (0 : ℝ) ≤ 1 + t := by linarith
        have hH0 : H 0 = 0 := by simp [H]
        have hF0 : F 0 = 0 := by simp [F, Audit.A2527s1.logLam]
        have hJt : J t = ((1 + t) - (1 + t)⁻¹) / t := by
          simp only [J, dslope_of_ne H ht, slope, vsub_eq_sub, sub_zero, hH0, smul_eq_mul, H]
          rw [Real.rpow_one, Real.rpow_neg hy 1, Real.rpow_one, div_eq_mul_inv, mul_comm]
        have hGt : G t = Audit.A2527s1.logLam lam (1 + t) / t := by
          simp only [G, dslope_of_ne F ht, slope, vsub_eq_sub, sub_zero, hF0, smul_eq_mul, F]
          rw [div_eq_mul_inv, mul_comm]
        rw [pow_one, hJt, hGt, inv_div]
        field_simp [ht]
    unfold Audit.A2527s1.bStarCoeff
    rw [← hev.iteratedDeriv_eq n, hProd.2 n]
  unfold Audit.A2527.claim_1 Audit.A2527s1.claim_1
  constructor
  · intro h lam x n r hlam hr
    have h1 := h lam hlam x n
    refine ⟨?_, ?_, ?_⟩
    · rw [hbStar n lam x hlam, hb n lam x 1 hlam, hb n lam (x - 1) 1 hlam]
      exact h1.1
    · have h2 := h1.2 r hr
      simp_rw [hb _ lam x r hlam, hS, hBer]
      convert h2 using 2 with m
      ring
    · intro t ht1 ht0 hlog
      have hy : 0 < 1 + t := by linarith
      have hy0 : 1 + t ≠ 0 := hy.ne'
      refine ⟨?_, ?_⟩
      · field_simp [hy0, hlog]
        ring
      · rw [Real.rpow_sub hy x 1, Real.rpow_one]
        field_simp [hy0, hlog]
        ring
  · intro h a ha x n
    refine ⟨?_, ?_⟩
    · have h1 := (h a x n 1 ha Nat.zero_lt_one).1
      rw [hbStar n a x ha, hb n a x 1 ha, hb n a (x - 1) 1 ha] at h1
      exact h1
    · intro r hr
      have h2 := (h a x n r ha hr).2.1
      simp_rw [hb _ a x r ha, hS, hBer] at h2
      convert h2 using 2 with m
      ring

end Sub.S2527s1
