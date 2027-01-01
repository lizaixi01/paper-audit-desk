import Mathlib
import Audit.A10907

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11431

open Audit.A10907

theorem fl104_bound (σ Θ γ c : ℝ) (hs : 0 < σ) (ht : 0 < Θ) (hg : 0 ≤ γ)
    (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ M : ℝ, ∀ (n : ℕ) (μ : Fin n → ℝ) (z : Samples (n+1)),
      (∀ j, (channelAmp σ μ z j)^2 * Θ < γ) →
      ∀ i : Fin n, |μ i| ≤ c → |z (i.succ,false)| ≤ M := by
  let B := Real.sqrt (γ / (σ^2 * Θ))
  have hp := mul_pos (pow_pos hs 2) ht
  have hreal (x y : ℝ) (h : (σ * Real.sqrt (x^2 + y^2))^2 * Θ < γ) : |x| ≤ B := by
    rw [mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg x) (sq_nonneg y))] at h
    apply (Real.le_sqrt (abs_nonneg x) (div_nonneg hg hp.le)).2
    rw [sq_abs]
    refine (le_add_of_nonneg_right (sq_nonneg y)).trans ((le_div_iff₀ hp).2 ?_)
    rw [← mul_assoc, mul_comm (x^2 + y^2)]
    exact h.le
  have hd : 0 < Real.sqrt (1 - c^2) := by
    apply Real.sqrt_pos.2
    apply sub_pos.2
    simpa only [one_pow] using (sq_lt_sq₀ hc zero_le_one).2 hc1
  refine ⟨(B + c * B) / Real.sqrt (1 - c^2), ?_⟩
  intro n μ z hz i hi
  let d := Real.sqrt (1 - μ i ^ 2)
  have h0 : |z (0,false)| ≤ B := hreal _ (z (0,true)) (hz 0)
  have hi' : |d * z (i.succ,false) + μ i * z (0,false)| ≤ B :=
    hreal _ (d * z (i.succ,true) + μ i * z (0,true)) (hz i.succ)
  have hd' : Real.sqrt (1 - c^2) ≤ d := by
    apply Real.sqrt_le_sqrt
    apply sub_le_sub_left
    exact sq_le_sq.2 (hi.trans (le_abs_self c))
  have hμ : |μ i * z (0,false)| ≤ c * B := by
    rw [abs_mul]
    exact mul_le_mul hi h0 (abs_nonneg _) hc
  apply (le_div_iff₀ hd).2
  calc
    |z (i.succ,false)| * Real.sqrt (1 - c^2) ≤ |z (i.succ,false)| * d :=
      mul_le_mul_of_nonneg_left hd' (abs_nonneg _)
    _ = |d * z (i.succ,false)| := by
      rw [abs_mul, abs_of_nonneg (hd.le.trans hd'), mul_comm]
    _ = |(d * z (i.succ,false) + μ i * z (0,false)) - μ i * z (0,false)| := by
      rw [add_sub_cancel_right]
    _ ≤ B + c * B := (abs_sub _ _).trans (add_le_add hi' hμ)

open Audit.A10907 MeasureTheory ProbabilityTheory

theorem fl104_box (M : ℝ) :
    ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∀ (n : ℕ) (s : Finset (Fin n)),
      (sourceLaw (n+1)).real {z | ∀ i ∈ s, |z (i.succ,false)| ≤ M} ≤ p ^ s.card := by
  let ν := gaussianReal 0 (1/2)
  refine ⟨ν.real (Set.Iic M), measureReal_nonneg, ?_, ?_⟩
  · have hac : (volume : Measure ℝ) ≪ ν :=
      gaussianReal_absolutelyContinuous' 0 (by positivity)
    have htail : ν (Set.Ioi M) ≠ 0 := by
      intro h
      have hvol := hac h
      simp only [Real.volume_Ioi, ENNReal.top_ne_zero] at hvol
    apply sub_pos.mp
    rw [← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic]
    exact ENNReal.toReal_pos htail (measure_ne_top _ _)
  · intro n s
    let e : Fin n ↪ Fin (n+1) × Bool :=
      ⟨fun i => (i.succ, false), fun _ _ h => Fin.succ_injective n (congrArg Prod.fst h)⟩
    let B : Set (Samples (n+1)) := (s.map e : Set (Fin (n+1) × Bool)).pi (fun _ => Set.Iic M)
    have hB : {z : Samples (n+1) | ∀ i ∈ s, |z (i.succ,false)| ≤ M} ⊆ B := by
      intro z hz
      change ∀ j ∈ s.map e, z j ≤ M
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact (le_abs_self _).trans (hz i hi)
    unfold sourceLaw
    refine (measureReal_mono hB).trans ?_
    unfold B ν
    rw [measureReal_def, Measure.pi_pi_finset, Finset.prod_const, Finset.card_map,
      ENNReal.toReal_pow, measureReal_def]

open Audit.A10907 Filter
open scoped Topology

theorem fl104p_continuous : Continuous besselZero := by
  unfold besselZero
  apply Continuous.div_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x u : ℝ => Real.cos (x * Real.sin u))
  change Continuous (fun p : ℝ × ℝ => Real.cos (p.1 * Real.sin p.2))
  fun_prop

theorem fl104p_bound (x : ℝ) : |besselZero x| ≤ 1 := by
  rw [besselZero, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun u : ℝ => Real.cos (x * Real.sin u)) (a := 0) (b := Real.pi) (C := 1)
    (fun _ _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos Real.pi_pos] using h

theorem fl104_ports (W : ℝ) (hne : ∀ n : ℕ, ∀ i : Fin n, |portCorr n W i| ≠ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ s : Finset (Fin n), s.card = k ∧ ∀ i ∈ s, |portCorr n W i| ≤ c := by
  let a := 2 * Real.pi * W
  have ha : |besselZero a| < 1 := by
    apply lt_of_le_of_ne (fl104p_bound a)
    simpa [portCorr, a] using hne 1 0
  obtain ⟨c, hca, hc⟩ := exists_between ha
  refine ⟨c, (abs_nonneg _).trans hca.le, hc, ?_⟩
  intro k
  have hall : ∀ᶠ n : ℕ in atTop, ∀ j : Fin k,
      |besselZero (a - a * j.val / n)| < c := by
    rw [Filter.eventually_all]
    intro j
    have ht : Tendsto (fun n : ℕ => a - a * j.val / n) atTop (𝓝 a) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub
        (tendsto_const_div_atTop_nhds_zero_nat (a * j.val))
    exact (fl104p_continuous.abs.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds hca)
  filter_upwards [eventually_ge_atTop k, hall] with n hn h
  let e : Fin k ↪ Fin n :=
    ⟨fun j => ⟨n - (j.val + 1), by omega⟩, by
      intro i j hij
      have he := congrArg Fin.val hij
      change n - (i.val + 1) = n - (j.val + 1) at he
      apply Fin.ext
      omega⟩
  refine ⟨Finset.univ.map e, by simp, ?_⟩
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
  have hn0 : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt ((Nat.zero_le j.val).trans_lt (j.isLt.trans_le hn)))
  have hv : ((e j).val : ℝ) + 1 = (n : ℝ) - j.val := by
    rw [← Nat.cast_sub (show j.val ≤ n by omega), ← Nat.cast_add_one]
    exact congrArg (Nat.cast : ℕ → ℝ) (show n - (j.val + 1) + 1 = n - j.val by omega)
  have heq : 2 * Real.pi * (((e j).val : ℝ) + 1) * W / n = a - a * j.val / n := by
    rw [hv, show 2 * Real.pi * ((n : ℝ) - j.val) * W = a * n - a * j.val by
      unfold a
      ring, sub_div, mul_div_cancel_right₀ _ hn0]
  rw [portCorr, heq]
  exact (h j).le

open Audit.A10907 MeasureTheory Filter
open scoped Topology

-- 源码 336–340、424 行，N = n+1。在远端取任意固定 k 个端口，
-- 以其独立实高斯坐标给出中断概率的统一上界 p^k。
-- [REPAIR] IMPLICIT_GUARD: 定理8按第II-D节及L446的共享参考高斯模型，固定非负长度W，逐N按L146重排等距端口，不指任意相关序列或L130全部两两协方差。L337排除完全相关，故W>0。按L106–113、211–220取正尺度σ、正功率比Θ和非负门限γ，保留零门限。L340逐因子小于一不足以推出极限，另证。
theorem prove_claim_9 : Audit.A10907.claim_9 := by
  intro W σ Θ γ _hW hs ht hg hne
  obtain ⟨c, hc, hc1, hports⟩ := fl104_ports W hne
  obtain ⟨M, hbound⟩ := fl104_bound σ Θ γ c hs ht hg hc hc1
  obtain ⟨p, hp, hp1, hbox⟩ := fl104_box M
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg
  intro ε hε
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hp hp1
  obtain ⟨k, hk⟩ := ((tendsto_order.mp hpow).2 ε hε).exists
  filter_upwards [hports k] with n hn
  obtain ⟨s, hcard, hcorr⟩ := hn
  refine lt_of_le_of_lt ?_ ((hbox n s).trans_lt ?_)
  · have hmap : Measurable (channelAmp σ (portCorr n W)) := by
      refine measurable_pi_iff.mpr fun j => ?_
      cases j using Fin.cases <;> simp [channelAmp] <;> fun_prop
    have hevent : MeasurableSet {x : Fin (n+1) → ℝ | ∀ j, (x j)^2 * Θ < γ} := by
      rw [Set.ofPred_forall]
      refine MeasurableSet.iInter fun j => ?_
      apply measurableSet_lt <;> fun_prop
    rw [outage, ampLaw, measureReal_def, Measure.map_apply hmap hevent, measureReal_def]
    unfold sourceLaw
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro z hz i hi
    exact hbound n (portCorr n W) z hz i (hcorr i hi)
  · rw [hcard]
    exact hk

end Sub.S11431
