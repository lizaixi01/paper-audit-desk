import Mathlib
import Audit.A2532
import Audit.A2532s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2532s11

private lemma tupleSum_eq_multinomial (w : ℕ → ℝ) (r n : ℕ) :
    Audit.A2532.tupleSum w r n =
      ∑ l ∈ (Finset.univ : Finset (Fin r → Fin (n + 1))).filter
        (fun l => (∑ i : Fin r, (l i : ℕ)) = n),
        (Nat.multinomial (Finset.univ : Finset (Fin r)) (fun i => (l i : ℕ)) : ℝ) *
          ∏ i : Fin r, w (l i : ℕ) := by
  induction r generalizing n with
  | zero =>
    simp only [Audit.A2532.tupleSum, Finset.univ_unique]
    by_cases hn : n = 0
    · subst hn
      simp
    · have hne : (0 : ℕ) ≠ n := Ne.symm hn
      simp [hn, hne]
  | succ r ih =>
    rw [Audit.A2532.tupleSum]
    simp_rw [ih]
    have hsplit :
        (∑ l ∈ (Finset.univ : Finset (Fin (r + 1) → Fin (n + 1))).filter
            (fun l => (∑ i : Fin (r + 1), (l i : ℕ)) = n),
            (Nat.multinomial (Finset.univ : Finset (Fin (r + 1)))
              (fun i => (l i : ℕ)) : ℝ) *
              ∏ i : Fin (r + 1), w (l i : ℕ)) =
          ∑ i ∈ Finset.range (n + 1),
            w i * (∑ l' ∈ (Finset.univ : Finset (Fin r → Fin (n - i + 1))).filter
              (fun l' => (∑ j : Fin r, (l' j : ℕ)) = n - i),
              (Nat.multinomial (Finset.univ : Finset (Fin r))
                (fun j => (l' j : ℕ)) : ℝ) *
                ∏ j : Fin r, w (l' j : ℕ)) * (n.choose i : ℝ) := by
      let S := (Finset.univ : Finset (Fin (r + 1) → Fin (n + 1))).filter
        (fun l => (∑ i : Fin (r + 1), (l i : ℕ)) = n)
      let T := (Finset.range (n + 1)).sigma (fun i =>
        (Finset.univ : Finset (Fin r → Fin (n - i + 1))).filter
          (fun l' => (∑ j : Fin r, (l' j : ℕ)) = n - i))
      have hbij :
          ∑ l ∈ S,
            (Nat.multinomial (Finset.univ : Finset (Fin (r + 1)))
              (fun i => (l i : ℕ)) : ℝ) * ∏ i : Fin (r + 1), w (l i : ℕ) =
          ∑ p ∈ T,
            (Nat.multinomial (Finset.univ : Finset (Fin r))
              (fun j => (p.2 j : ℕ)) : ℝ) * (n.choose p.1 : ℝ) *
              (w p.1 * ∏ j : Fin r, w (p.2 j : ℕ)) := by
        refine Finset.sum_nbij'
          (fun l => ⟨(l 0 : ℕ), fun j =>
            ⟨min (l j.succ : ℕ) (n - (l 0 : ℕ)), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩)
          (fun p => Fin.cons
            ⟨min p.1 n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
            (fun j => ⟨min (p.2 j : ℕ) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩))
          ?_ ?_ ?_ ?_ ?_
        · intro l hl
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
          have hsum : (l 0 : ℕ) + ∑ k : Fin r, (l k.succ : ℕ) = n := by
            have h0 := (Finset.mem_filter.mp hl).2
            rwa [Fin.sum_univ_succ (f := fun i => (l i : ℕ))] at h0
          have h0_lt : (l 0 : ℕ) < n + 1 := Nat.lt_succ_of_le (Nat.le.intro hsum)
          have hle : ∀ j : Fin r, (l j.succ : ℕ) ≤ n - (l 0 : ℕ) := by
            intro j
            have hk : (l j.succ : ℕ) ≤ ∑ k : Fin r, (l k.succ : ℕ) :=
              Finset.single_le_sum (f := fun k : Fin r => (l k.succ : ℕ))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          refine ⟨h0_lt, Finset.mem_univ _, ?_⟩
          have hcongr : (∑ j : Fin r, min (l j.succ : ℕ) (n - (l 0 : ℕ))) =
              ∑ j : Fin r, (l j.succ : ℕ) :=
            Finset.sum_congr rfl fun j _ => min_eq_left (hle j)
          simp only [Fin.val_mk, hcongr]
          omega
        · intro p hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [Fin.sum_univ_succ (f := fun i => _)]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_mk]
          have hp1 : p.1 ≤ n := Nat.lt_succ_iff.mp hp.1
          have hp2 : ∀ j : Fin r, (p.2 j : ℕ) ≤ n := fun j =>
            Nat.le_trans (Nat.lt_succ_iff.mp (p.2 j).isLt) (Nat.sub_le n p.1)
          have hcongr : (∑ j : Fin r, min (p.2 j : ℕ) n) = ∑ j : Fin r, (p.2 j : ℕ) :=
            Finset.sum_congr rfl fun j _ => min_eq_left (hp2 j)
          rw [min_eq_left hp1, hcongr, hp.2.2]
          omega
        · intro l hl
          have hsum : (l 0 : ℕ) + ∑ k : Fin r, (l k.succ : ℕ) = n := by
            have h0 := (Finset.mem_filter.mp hl).2
            rwa [Fin.sum_univ_succ (f := fun i => (l i : ℕ))] at h0
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cons_zero, Fin.val_mk]
            exact min_eq_left (by omega)
          · simp only [Fin.cons_succ, Fin.val_mk]
            have hk : (l j.succ : ℕ) ≤ ∑ k : Fin r, (l k.succ : ℕ) :=
              Finset.single_le_sum (f := fun k : Fin r => (l k.succ : ℕ))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            rw [min_eq_left (by omega), min_eq_left (by omega)]
        · intro p hp
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hp
          have hp1 : p.1 ≤ n := Nat.lt_succ_iff.mp hp.1
          have hp2 : ∀ j : Fin r, (p.2 j : ℕ) ≤ n := fun j =>
            Nat.le_trans (Nat.lt_succ_iff.mp (p.2 j).isLt) (Nat.sub_le n p.1)
          have hmin1 : min p.1 n = p.1 := min_eq_left hp1
          refine Sigma.ext (by simp [hmin1]) ?_
          refine Function.hfunext rfl fun j j' hj => ?_
          cases hj
          refine (Fin.heq_ext_iff (by simp [hmin1])).mpr ?_
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_mk, hmin1, min_eq_left (hp2 j)]
          have hj_le : (p.2 j : ℕ) ≤ n - p.1 := Nat.lt_succ_iff.mp (p.2 j).isLt
          exact min_eq_left hj_le
        · intro l hl
          have hsum : (l 0 : ℕ) + ∑ k : Fin r, (l k.succ : ℕ) = n := by
            have h0 := (Finset.mem_filter.mp hl).2
            rwa [Fin.sum_univ_succ (f := fun i => (l i : ℕ))] at h0
          have hle : ∀ j : Fin r, (l j.succ : ℕ) ≤ n - (l 0 : ℕ) := by
            intro j
            have hk : (l j.succ : ℕ) ≤ ∑ k : Fin r, (l k.succ : ℕ) :=
              Finset.single_le_sum (f := fun k : Fin r => (l k.succ : ℕ))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
            omega
          have hprod : ∏ i : Fin (r + 1), w (l i : ℕ) =
              w (l 0 : ℕ) * ∏ j : Fin r, w (l j.succ : ℕ) :=
            Fin.prod_univ_succ (fun i => w (l i : ℕ))
          have hmult :
              Nat.multinomial (Finset.univ : Finset (Fin (r + 1))) (fun i => (l i : ℕ)) =
                Nat.multinomial (Finset.univ : Finset (Fin r)) (fun j => (l j.succ : ℕ)) *
                  n.choose (l 0 : ℕ) := by
            have h1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (r + 1)))
              (fun i => (l i : ℕ))
            have h2 := Nat.multinomial_spec (Finset.univ : Finset (Fin r))
              (fun j => (l j.succ : ℕ))
            have hsum_eq : ∑ i : Fin (r + 1), (l i : ℕ) = n := (Finset.mem_filter.mp hl).2
            have hsum_tail : ∑ j : Fin r, (l j.succ : ℕ) = n - (l 0 : ℕ) := by omega
            rw [hsum_eq, Fin.prod_univ_succ (f := fun i => (l i : ℕ).factorial)] at h1
            rw [hsum_tail] at h2
            have hmul_ch : n.choose (l 0 : ℕ) * ((l 0 : ℕ).factorial * (n - (l 0 : ℕ)).factorial) =
                n.factorial := by
              have hch := Nat.choose_mul_factorial_mul_factorial (show (l 0 : ℕ) ≤ n by omega)
              linarith
            have hpos : 0 < (l 0 : ℕ).factorial * ∏ j : Fin r, (l j.succ : ℕ).factorial := by
              positivity
            apply Nat.eq_of_mul_eq_mul_left hpos
            calc
              ((l 0 : ℕ).factorial * ∏ j : Fin r, (l j.succ : ℕ).factorial) *
                  Nat.multinomial (Finset.univ : Finset (Fin (r + 1))) (fun i => (l i : ℕ))
                = n.factorial := h1
              _ = n.choose (l 0 : ℕ) * ((l 0 : ℕ).factorial * (n - (l 0 : ℕ)).factorial) :=
                  hmul_ch.symm
              _ = n.choose (l 0 : ℕ) * ((l 0 : ℕ).factorial *
                    ((∏ j : Fin r, (l j.succ : ℕ).factorial) *
                      Nat.multinomial (Finset.univ : Finset (Fin r))
                        (fun j => (l j.succ : ℕ)))) := by
                  rw [h2]
              _ = ((l 0 : ℕ).factorial * ∏ j : Fin r, (l j.succ : ℕ).factorial) *
                    (Nat.multinomial (Finset.univ : Finset (Fin r)) (fun j => (l j.succ : ℕ)) *
                      n.choose (l 0 : ℕ)) := by
                  ring
          dsimp only [Fin.val_mk]
          simp_rw [min_eq_left (hle _)]
          rw [hprod, hmult]
          push_cast
          ring
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l' _ => ?_
      ring
    exact hsplit.symm

private lemma logD_zero : Audit.A2532.logD 0 = PowerSeries.log ℝ := by
  unfold Audit.A2532.logD
  simp only [↓reduceIte]
  symm
  exact PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X (PowerSeries.exp ℝ - 1)
    (by simp [PowerSeries.constantCoeff_exp])
    Audit.A2532.eo
    PowerSeries.HasSubst.log
    (by
      rw [PowerSeries.subst_sub PowerSeries.HasSubst.log,
          PowerSeries.subst_exp_log ℝ,
          ← PowerSeries.coe_substAlgHom PowerSeries.HasSubst.log (R := ℝ),
          map_one]
      ring)

private lemma hasFPowerSeriesAt_logLam (a : ℝ) :
    HasFPowerSeriesAt (Audit.A2532s11.logLam a)
      (FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff n (Audit.A2532.logD a))) 0 := by
  by_cases ha : a = 0
  · subst ha
    have hfun : Audit.A2532s11.logLam 0 = fun t => Real.log (1 + t) := by
      ext t
      simp [Audit.A2532s11.logLam]
    have hser :
        FormalMultilinearSeries.ofScalars ℝ
            (fun n => PowerSeries.coeff n (Audit.A2532.logD 0)) =
          FormalMultilinearSeries.ofScalars ℝ (fun n : ℕ => -(-1 : ℝ) ^ n / n) := by
      congr 1
      ext n
      rw [logD_zero, PowerSeries.coeff_log]
      rcases n with _ | n
      · simp
      · simp [pow_succ]
    rw [hfun, hser]
    exact hasFPowerSeriesAt_log_one_add
  · have hfun : Audit.A2532s11.logLam a = a⁻¹ • ((fun t : ℝ => (1 + t) ^ a) - fun _ => (1 : ℝ)) := by
      ext t
      simp [Audit.A2532s11.logLam, ha, smul_eq_mul, div_eq_inv_mul]
    have h1 : HasFPowerSeriesAt (fun t : ℝ => (1 + t) ^ a)
        (FormalMultilinearSeries.ofScalars ℝ
          (fun n => PowerSeries.coeff n (Audit.A2532.binP a))) 0 := by
      convert Real.one_add_rpow_hasFPowerSeriesAt_zero (a := a) using 1
      congr 1
      ext n
      simp [Audit.A2532.binP, PowerSeries.binomialSeries_coeff, smul_eq_mul]
    have h2 : HasFPowerSeriesAt (fun _ : ℝ => (1 : ℝ))
        (FormalMultilinearSeries.ofScalars ℝ (fun n => PowerSeries.coeff n (1 : PowerSeries ℝ))) 0 := by
      convert hasFPowerSeriesAt_const (𝕜 := ℝ) (E := ℝ) (c := (1 : ℝ)) (e := (0 : ℝ)) using 1
      ext n
      rcases n with _ | n <;> simp [constFormalMultilinearSeries]
    have hsub := h1.sub h2
    have hsmul := hsub.const_smul (c := a⁻¹)
    have hser :
        a⁻¹ • (FormalMultilinearSeries.ofScalars ℝ
              (fun n => PowerSeries.coeff n (Audit.A2532.binP a)) -
            FormalMultilinearSeries.ofScalars ℝ
              (fun n => PowerSeries.coeff n (1 : PowerSeries ℝ))) =
          FormalMultilinearSeries.ofScalars ℝ
            (fun n => PowerSeries.coeff n (Audit.A2532.logD a)) := by
      have hlog : Audit.A2532.logD a = Audit.A2532.splitLog a := by
        unfold Audit.A2532.logD
        rw [if_neg ha]
      refine FormalMultilinearSeries.ext fun n => ContinuousMultilinearMap.ext fun v => ?_
      simp [FormalMultilinearSeries.smul_apply, FormalMultilinearSeries.sub_apply,
        FormalMultilinearSeries.apply_eq_prod_smul_coeff, smul_eq_mul, hlog,
        Audit.A2532.splitLog, PowerSeries.coeff_C_mul]
      rcases n with _ | n <;> simp <;> ring
    rw [hfun, ← hser]
    exact hsmul

private lemma hasFPowerSeriesAt_of_hasSum_ofScalars {f : ℝ → ℝ} {u : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hs : ∀ t : ℝ, |t| < δ → HasSum (fun n : ℕ => u n * t ^ n) (f t)) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ u) 0 := by
  let r : NNReal := ⟨δ / 2, by positivity⟩
  have hr0 : (0 : ENNReal) < r := ENNReal.coe_pos.mpr (by simp [r]; exact half_pos hδ)
  have ht0 : |(r : ℝ)| < δ := by
    have hr_eq : (r : ℝ) = δ / 2 := rfl
    rw [hr_eq, abs_of_pos (half_pos hδ)]
    linarith
  have hsum0 := hs (r : ℝ) ht0
  have hrad : (r : ENNReal) ≤ (FormalMultilinearSeries.ofScalars ℝ u).radius := by
    refine FormalMultilinearSeries.le_radius_of_tendsto (FormalMultilinearSeries.ofScalars ℝ u)
      (l := 0) ?_
    have h0 := hsum0.summable.tendsto_atTop_zero
    have heq : (fun n : ℕ => ‖(FormalMultilinearSeries.ofScalars ℝ u) n‖ * (r : ℝ) ^ n) =
        (fun n : ℕ => ‖u n * (r : ℝ) ^ n‖) := by
      ext n
      rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
        Real.norm_of_nonneg r.coe_nonneg]
    rw [heq]
    exact h0.norm
  refine ⟨r, ⟨hrad, hr0, fun {y} hy => ?_⟩⟩
  rw [zero_add]
  have hy' : |y| < δ := by
    rw [Metric.mem_eball, edist_lt_coe] at hy
    have hlt : (nndist y 0 : ℝ) < (r : ℝ) := NNReal.coe_lt_coe.mpr hy
    have hr_eq : (r : ℝ) = δ / 2 := rfl
    rw [coe_nndist, dist_zero_right, Real.norm_eq_abs, hr_eq] at hlt
    linarith
  convert hs y hy' using 1
  ext n
  simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, smul_eq_mul, mul_comm]

private lemma hasFPowerSeriesAt_logLam_pow (a : ℝ) (r : ℕ) :
    HasFPowerSeriesAt (fun t => (Audit.A2532s11.logLam a t) ^ r)
      (FormalMultilinearSeries.ofScalars ℝ
        (fun k => PowerSeries.coeff k ((Audit.A2532.logD a) ^ r))) 0 := by
  induction r with
  | zero =>
    simp only [pow_zero]
    convert hasFPowerSeriesAt_const (𝕜 := ℝ) (E := ℝ) (c := (1 : ℝ)) (e := (0 : ℝ)) using 1
    ext k
    rcases k with _ | k <;> simp [constFormalMultilinearSeries]
  | succ r ih =>
    obtain ⟨ρ₁, hρ₁⟩ := hasFPowerSeriesAt_logLam a
    obtain ⟨ρ₂, hρ₂⟩ := ih
    let ρ := min ρ₁ ρ₂
    have hρ0 : 0 < ρ := lt_min hρ₁.r_pos hρ₂.r_pos
    obtain ⟨δ, _, hδ0, hδρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hρ0
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp hδ0
    refine hasFPowerSeriesAt_of_hasSum_ofScalars hδ_pos (fun t ht => ?_)
    have ht_ball : t ∈ Metric.eball (0 : ℝ) ρ := by
      rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr ht |>.trans hδρ
    have ht1 : t ∈ Metric.eball (0 : ℝ) ρ₁ :=
      Metric.eball_subset_eball (min_le_left _ _) ht_ball
    have ht2 : t ∈ Metric.eball (0 : ℝ) ρ₂ :=
      Metric.eball_subset_eball (min_le_right _ _) ht_ball
    have hs1 : HasSum (fun n => PowerSeries.coeff n (Audit.A2532.logD a) * t ^ n)
        (Audit.A2532s11.logLam a t) := by
      convert hρ₁.hasSum ht1 using 1
      · ext n
        simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, smul_eq_mul,
          mul_comm]
      · simp
    have hs2 : HasSum (fun n => PowerSeries.coeff n ((Audit.A2532.logD a) ^ r) * t ^ n)
        ((Audit.A2532s11.logLam a t) ^ r) := by
      convert hρ₂.hasSum ht2 using 1
      · ext n
        simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, smul_eq_mul,
          mul_comm]
      · simp
    have hnorm1 : Summable (fun n => ‖PowerSeries.coeff n (Audit.A2532.logD a) * t ^ n‖) := by
      have hsm := (FormalMultilinearSeries.ofScalars ℝ
        (fun n => PowerSeries.coeff n (Audit.A2532.logD a))).summable_norm_mul_pow
        (lt_of_lt_of_le (Metric.mem_eball.mp ht1) hρ₁.r_le)
      convert hsm using 1
      ext n
      simp [norm_mul, norm_pow]
    have hnorm2 : Summable (fun n => ‖PowerSeries.coeff n ((Audit.A2532.logD a) ^ r) * t ^ n‖) := by
      have hsm := (FormalMultilinearSeries.ofScalars ℝ
        (fun n => PowerSeries.coeff n ((Audit.A2532.logD a) ^ r))).summable_norm_mul_pow
        (lt_of_lt_of_le (Metric.mem_eball.mp ht2) hρ₂.r_le)
      convert hsm using 1
      ext n
      simp [norm_mul, norm_pow]
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [hs1.tsum_eq, hs2.tsum_eq] at hprod
    have hpow : (Audit.A2532s11.logLam a t) ^ (r + 1) =
        Audit.A2532s11.logLam a t * (Audit.A2532s11.logLam a t) ^ r := by ring
    rw [hpow]
    convert hprod using 1
    ext k
    rw [pow_succ', PowerSeries.coeff_mul, Finset.sum_mul]
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hpow_eq : t ^ i * t ^ (k - i) = t ^ k := by
      rw [← pow_add, Nat.add_sub_of_le hi_le]
    rw [← hpow_eq]
    ring

private lemma logD_eq_X_mul_dropX (a : ℝ) :
    Audit.A2532.logD a = PowerSeries.X * Audit.A2532.dropX (Audit.A2532.logD a) := by
  ext n
  rcases n with _ | n
  · simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X,
      zero_mul]
    by_cases ha : a = 0
    · subst ha
      rw [logD_zero, PowerSeries.constantCoeff_log]
    · unfold Audit.A2532.logD
      rw [if_neg ha, Audit.A2532.splitLog, map_mul, map_sub,
        Audit.A2532.binP, PowerSeries.binomialSeries_constantCoeff, map_one, sub_self, mul_zero]
  · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
    simp [Audit.A2532.dropX]

private lemma degenerateDaehee_zero (a : ℝ) (r : ℕ) :
    Audit.A2532.degenerateDaehee a 0 r = (Audit.A2532.dropX (Audit.A2532.logD a)) ^ r := by
  rw [Audit.A2532.degenerateDaehee, Audit.A2532.binP, PowerSeries.binomialSeries_zero, mul_one]

private lemma coeff_logD_pow (a : ℝ) (r k : ℕ) :
    PowerSeries.coeff k ((Audit.A2532.logD a) ^ r) =
      if k < r then 0 else Audit.A2532.eg (Audit.A2532.degenerateDaehee a 0 r) (k - r) /
        ((k - r).factorial : ℝ) := by
  rw [logD_eq_X_mul_dropX a, mul_pow, degenerateDaehee_zero]
  by_cases hkr : k < r
  · rw [if_pos hkr, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  · rw [if_neg hkr]
    have hrk : r ≤ k := Nat.le_of_not_lt hkr
    rw [PowerSeries.coeff_X_pow_mul', if_pos hrk, Audit.A2532.eg]
    have hfac : ((k - r).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hfac]

private lemma hasSum_eg_logLam_pow (a : ℝ) (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ => Audit.A2532.eg (Audit.A2532.degenerateDaehee a 0 r) n *
        t ^ (n + r) / (Nat.factorial n : ℝ)) ((Audit.A2532s11.logLam a t) ^ r) := by
  obtain ⟨ρ, hρ⟩ := hasFPowerSeriesAt_logLam_pow a r
  obtain ⟨δ, _, hδ0, hδρ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hρ.r_pos
  have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mp hδ0
  refine ⟨δ, hδ_pos, fun t ht => ?_⟩
  have ht_ball : t ∈ Metric.eball (0 : ℝ) ρ := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mpr ht |>.trans hδρ
  have hsum := hρ.hasSum ht_ball
  rw [zero_add] at hsum
  have hsum' : HasSum (fun k : ℕ => PowerSeries.coeff k ((Audit.A2532.logD a) ^ r) * t ^ k)
      ((Audit.A2532s11.logLam a t) ^ r) := by
    convert hsum using 1
    ext k
    simp [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, smul_eq_mul,
      mul_comm]
  have hzero : (∑ k ∈ Finset.range r,
      PowerSeries.coeff k ((Audit.A2532.logD a) ^ r) * t ^ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [coeff_logD_pow, if_pos (Finset.mem_range.mp hk), zero_mul]
  have hsum'' := (hasSum_nat_add_iff' r).mpr (by simpa [hzero] using hsum')
  rw [hzero, sub_zero] at hsum''
  have hfun : (fun n : ℕ => Audit.A2532.eg (Audit.A2532.degenerateDaehee a 0 r) n *
        t ^ (n + r) / (Nat.factorial n : ℝ)) =
      (fun n : ℕ => PowerSeries.coeff (n + r) ((Audit.A2532.logD a) ^ r) * t ^ (n + r)) := by
    ext n
    rw [coeff_logD_pow, if_neg (by omega), Nat.add_sub_cancel_right]
    ring
  rw [hfun]
  exact hsum''

theorem solution : Audit.A2532.claim_11 ↔ Audit.A2532s11.claim_1 := by
  unfold Audit.A2532.claim_11 Audit.A2532s11.claim_1
  constructor
  · intro h lam D Dr hD hDr r n hr
    have hD_eq : ∀ k : ℕ, D k = Audit.A2532.eg (Audit.A2532.degenerateDaehee lam 0 1) k := by
      intro k
      obtain ⟨δ₁, hδ₁, hs₁⟩ := hD
      have hfp1 : HasFPowerSeriesAt (Audit.A2532s11.logLam lam)
          (FormalMultilinearSeries.ofScalars ℝ
            (fun m => if m = 0 then 0 else D (m - 1) / ((m - 1).factorial : ℝ))) 0 := by
        refine hasFPowerSeriesAt_of_hasSum_ofScalars hδ₁ (fun t ht => ?_)
        have ht_sum := hs₁ t ht
        refine (hasSum_nat_add_iff' 1).mp ?_
        simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero, Nat.add_sub_cancel]
        have hfun : (fun n : ℕ => (if n + 1 = 0 then 0 else D n / (n.factorial : ℝ)) * t ^ (n + 1)) =
            (fun n : ℕ => D n * t ^ (n + 1) / (n.factorial : ℝ)) := by
          ext n
          rw [if_neg (Nat.succ_ne_zero n)]
          ring
        rw [hfun]
        exact ht_sum
      have hfp2 : HasFPowerSeriesAt (Audit.A2532s11.logLam lam)
          (FormalMultilinearSeries.ofScalars ℝ
            (fun k => PowerSeries.coeff k ((Audit.A2532.logD lam) ^ 1))) 0 := by
        simpa only [pow_one] using hasFPowerSeriesAt_logLam_pow lam 1
      have heq := hfp1.eq_formalMultilinearSeries hfp2
      have hcoeff := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ =>
        p (k + 1) (fun _ => 1)) heq
      simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const_one,
        FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, one_mul, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel] at hcoeff
      rw [coeff_logD_pow, if_neg (by omega), Nat.add_sub_cancel] at hcoeff
      have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac] at hcoeff
      exact hcoeff
    have hDr_eq : Dr r n = Audit.A2532.eg (Audit.A2532.degenerateDaehee lam 0 r) n := by
      obtain ⟨δ₁, hδ₁, hs₁⟩ := hDr r hr
      have hfp1 : HasFPowerSeriesAt (fun t => (Audit.A2532s11.logLam lam t) ^ r)
          (FormalMultilinearSeries.ofScalars ℝ
            (fun m => if m < r then 0 else Dr r (m - r) / ((m - r).factorial : ℝ))) 0 := by
        refine hasFPowerSeriesAt_of_hasSum_ofScalars hδ₁ (fun t ht => ?_)
        have ht_sum := hs₁ t ht
        have hz : (∑ m ∈ Finset.range r,
            (if m < r then 0 else Dr r (m - r) / ((m - r).factorial : ℝ)) * t ^ m) = 0 := by
          refine Finset.sum_eq_zero fun m hm => ?_
          rw [if_pos (Finset.mem_range.mp hm), zero_mul]
        have hsub0 : (Audit.A2532s11.logLam lam t) ^ r =
            (Audit.A2532s11.logLam lam t) ^ r - ∑ m ∈ Finset.range r,
              (if m < r then 0 else Dr r (m - r) / ((m - r).factorial : ℝ)) * t ^ m := by
          rw [hz, sub_zero]
        refine (hasSum_nat_add_iff' r).mp ?_
        have hfun : (fun m : ℕ =>
            (if m + r < r then 0 else Dr r (m + r - r) / ((m + r - r).factorial : ℝ)) *
              t ^ (m + r)) =
            (fun m : ℕ => Dr r m * t ^ (m + r) / (m.factorial : ℝ)) := by
          ext m
          rw [if_neg (by omega), Nat.add_sub_cancel_right]
          ring
        rw [hfun, ← hsub0]
        exact ht_sum
      have hfp2 := hasFPowerSeriesAt_logLam_pow lam r
      have heq := hfp1.eq_formalMultilinearSeries hfp2
      have hcoeff := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ =>
        p (n + r) (fun _ => 1)) heq
      simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const_one,
        FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, one_mul] at hcoeff
      rw [if_neg (by omega), Nat.add_sub_cancel_right,
        coeff_logD_pow, if_neg (by omega), Nat.add_sub_cancel_right] at hcoeff
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac] at hcoeff
      exact hcoeff
    rw [hDr_eq, h lam n r]
    have hD_fun : Audit.A2532.eg (Audit.A2532.degenerateDaehee lam 0 1) = D := by
      ext k
      exact (hD_eq k).symm
    rw [hD_fun]
    exact tupleSum_eq_multinomial D r n
  · intro h a n r
    rcases r with _ | r
    · simp only [Audit.A2532.degenerateDaehee, pow_zero, one_mul, Audit.A2532.binP,
        PowerSeries.binomialSeries_zero, Audit.A2532.eg, Audit.A2532.tupleSum]
      rcases n with _ | n
      · simp
      · simp
    · have h1 := hasSum_eg_logLam_pow a 1
      have h2 : ∀ k : ℕ, 0 < k → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
          HasSum (fun m : ℕ => Audit.A2532.eg (Audit.A2532.degenerateDaehee a 0 k) m *
            t ^ (m + k) / (Nat.factorial m : ℝ)) ((Audit.A2532s11.logLam a t) ^ k) :=
        fun k _ => hasSum_eg_logLam_pow a k
      have hres := h a (Audit.A2532.eg (Audit.A2532.degenerateDaehee a 0 1))
        (fun k m => Audit.A2532.eg (Audit.A2532.degenerateDaehee a 0 k) m)
        (by simpa only [pow_one] using h1) h2 (r + 1) n (Nat.succ_pos r)
      rw [hres, ← tupleSum_eq_multinomial]

end Sub.S2532s11
