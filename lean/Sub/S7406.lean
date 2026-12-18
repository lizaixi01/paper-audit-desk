import Mathlib
import Audit.A3872

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7406

open Audit.A3872
open MeasureTheory ProbabilityTheory
open scoped BigOperators

lemma z_delta_second_moment {n S T N : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ η d B : ℝ}
    {c : Fin S → Ω → AuditE n} (p : AuditPost n S T Ω c) (s : Fin S) (k : Fin T)
    (hN : 0 < N) (hf : SmoothObjective f L) (hη : 0 < η)
    (hg : MemLp (fun ω => gradient f (c s ω)) 2 μ)
    (ho : ZeroOracle μ f L σ η p.history (fun _ => c s) (p.H s))
    (hb : (∫ ω, ‖gradient f (c s ω)‖ ^ 2 ∂μ) ≤ L * B)
    (hsmall : 2 * η ^ 2 * (n + 4 : ℝ) ^ 2 * N ≤ d ^ 2) :
    (∫ ω, ‖p.H s k ω - gradient (gaussianSmooth f η) (c s ω)‖ ^ 2 ∂μ) ≤
      2 * (n + 4 : ℝ) * (L * B + σ ^ 2) + (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N := by
  have hL : 0 < L := hf.1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hgc := audit_gradient_continuous hf
  have hsgc := audit_gaussian_gradient_continuous (η := η) hf
  have hsub : p.history k.val ≤ m := p.subordinate k.val
  have hX : StronglyMeasurable[p.history k.val] (c s) := p.knownCandidate s k
  have had : StronglyMeasurable[p.history k.val] (fun ω => gradient f (c s ω)) :=
    hgc.comp_stronglyMeasurable hX
  have hsm : MemLp (fun ω => gradient (gaussianSmooth f η) (c s ω)) 2 μ :=
    audit_gaussian_gradient_memLp hf hη (hX.mono hsub) hg
  have hc := audit_zero_centered ho hf hη k hsub hX hg
  have hsec := audit_zero_second_moment ho hL hη k hsub hX hg had
  have horth : (∫ ω, inner ℝ (gradient (gaussianSmooth f η) (c s ω))
      (p.H s k ω - gradient (gaussianSmooth f η) (c s ω)) ∂μ) = 0 :=
    audit_conditional_orthogonality hsub hsm hc.1 (hsgc.comp_stronglyMeasurable hX) hc.2
  have hsplit := audit_integral_add_sq hsm hc.1 horth
  have hcancel : (∫ ω, ‖p.H s k ω‖ ^ 2 ∂μ) =
      ∫ ω, ‖gradient (gaussianSmooth f η) (c s ω) +
        (p.H s k ω - gradient (gaussianSmooth f η) (c s ω))‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with ω
    have hω : gradient (gaussianSmooth f η) (c s ω) +
        (p.H s k ω - gradient (gaussianSmooth f η) (c s ω)) = p.H s k ω := by abel
    rw [hω]
  rw [← hcancel] at hsplit
  have hgnn : 0 ≤ ∫ ω, ‖gradient (gaussianSmooth f η) (c s ω)‖ ^ 2 ∂μ :=
    integral_nonneg (fun ω => sq_nonneg _)
  have hc6 : (n + 6 : ℝ) ^ 3 ≤ 4 * (n + 4 : ℝ) ^ 3 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [sq_nonneg (n : ℝ)]
  have hq : 2 * η ^ 2 * (n + 4 : ℝ) ^ 2 ≤ d ^ 2 / N := by
    rw [le_div_iff₀ hNpos]
    exact hsmall
  have het : η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 ≤ (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N := by
    have hmul : η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 ≤
        η ^ 2 / 2 * L ^ 2 * (4 * (n + 4 : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hc6 (by positivity)
    have h2 : η ^ 2 / 2 * L ^ 2 * (4 * (n + 4 : ℝ) ^ 3) =
        (n + 4 : ℝ) * L ^ 2 * (2 * η ^ 2 * (n + 4 : ℝ) ^ 2) := by ring
    rw [h2] at hmul
    refine hmul.trans ?_
    calc (n + 4 : ℝ) * L ^ 2 * (2 * η ^ 2 * (n + 4 : ℝ) ^ 2)
        ≤ (n + 4 : ℝ) * L ^ 2 * (d ^ 2 / N) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N := by ring
  have hmain : (∫ ω, ‖p.H s k ω - gradient (gaussianSmooth f η) (c s ω)‖ ^ 2 ∂μ) ≤
      η ^ 2 / 2 * L ^ 2 * (n + 6 : ℝ) ^ 3 +
        2 * (n + 4 : ℝ) * ((∫ ω, ‖gradient f (c s ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
    linarith [hsplit, hsec, hgnn]
  have hb2 : 2 * (n + 4 : ℝ) * ((∫ ω, ‖gradient f (c s ω)‖ ^ 2 ∂μ) + σ ^ 2) ≤
      2 * (n + 4 : ℝ) * (L * B + σ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith [hb]
  linarith [hmain, het, hb2]

lemma z_tail {n S T N : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ η d B : ℝ}
    {c : Fin S → Ω → AuditE n} (p : AuditPost n S T Ω c) (s : Fin S)
    (hN : 0 < N) (hT : 0 < T) (hf : SmoothObjective f L) (hη : 0 < η)
    (hg : MemLp (fun ω => gradient f (c s ω)) 2 μ)
    (ho : ZeroOracle μ f L σ η p.history (fun _ => c s) (p.H s))
    (hb : (∫ ω, ‖gradient f (c s ω)‖ ^ 2 ∂μ) ≤ L * B) (hB : 0 < B)
    (hsmall : 2 * η ^ 2 * (n + 4 : ℝ) ^ 2 * N ≤ d ^ 2)
    {t : ℝ} (ht : 0 < t) :
    (μ {ω | t * ((2 * (n + 4 : ℝ) * (L * B + σ ^ 2) +
      (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N) / T) ≤
      ‖(1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient (gaussianSmooth f η) (c s ω))‖ ^ 2}).toReal ≤ 1 / t := by
  have hL : 0 < L := hf.1
  have hDpos : 0 < 2 * (n + 4 : ℝ) * (L * B + σ ^ 2) + (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N := by
    have h1 : 0 < L * B := mul_pos hL hB
    have h2 : 0 < L * B + σ ^ 2 := by nlinarith [sq_nonneg σ]
    have h3 : 0 ≤ (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N := by positivity
    nlinarith [h2]
  have hmem : ∀ k : Fin T, MemLp (fun ω => p.H s k ω - gradient (gaussianSmooth f η) (c s ω)) 2 μ := by
    intro k
    exact (audit_zero_centered ho hf hη k (p.subordinate k.val) (p.knownCandidate s k) hg).1
  have hadapt : ∀ k : Fin T, StronglyMeasurable[p.history (k.val + 1)]
      (fun ω => p.H s k ω - gradient (gaussianSmooth f η) (c s ω)) := by
    intro k
    exact (p.adaptedSamples s k).sub (audit_gaussian_gradient_continuous (η := η) hf |>.comp_stronglyMeasurable
      (p.knownCandidate s (k.val + 1)))
  have hzero : ∀ k : Fin T, μ[fun ω => p.H s k ω - gradient (gaussianSmooth f η) (c s ω) |
      p.history k.val] =ᵐ[μ] 0 :=
    fun k => (audit_zero_centered ho hf hη k (p.subordinate k.val) (p.knownCandidate s k) hg).2
  have hvar : ∀ k : Fin T,
      (∫ ω, ‖p.H s k ω - gradient (gaussianSmooth f η) (c s ω)‖ ^ 2 ∂μ) ≤
        (Real.sqrt (2 * (n + 4 : ℝ) * (L * B + σ ^ 2) +
          (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N)) ^ 2 := by
    intro k
    rw [Real.sq_sqrt (le_of_lt hDpos)]
    exact z_delta_second_moment p s k hN hf hη hg ho hb hsmall
  have hmart := audit_martingale_mean_sq p.history p.increasing p.subordinate
    (fun k ω => p.H s k ω - gradient (gaussianSmooth f η) (c s ω)) hmem hadapt hzero hvar hT
  rw [Real.sq_sqrt (le_of_lt hDpos)] at hmart
  have havg : MemLp (fun ω => (1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient (gaussianSmooth f η) (c s ω))) 2 μ :=
    (memLp_finsetSum Finset.univ (fun k _ => hmem k)).const_smul (1 / (T : ℝ))
  exact audit_markov_sq havg (div_pos hDpos (Nat.cast_pos.2 hT)) ht hmart

lemma z_tail_bound {n N S T : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ D η : ℝ} {x₀ : AuditE n}
    (hn : 0 < n) (hN : 0 < N) (hS : 0 < S) (hT : 0 < T)
    (hf : SmoothObjective f L) (hσ : 0 < σ) (hD : 0 < D) (hη : 0 < η)
    (heta : η ≤ initialRadius f L x₀ / ((n + 4) * Real.sqrt (2 * N)))
    {r : Fin S → AuditRun n N Ω μ x₀ (fun _ => zeroStep n L σ D N)
      (zeroWeight n L (fun _ => zeroStep n L σ D N))}
    (hr : ∀ s, RunIntegrable μ f (r s) ∧
      ZeroOracle μ f L σ η (r s).history (fun k => (r s).X k.val) (r s).H)
    (hind : iIndepFun (fun s ω => runOutput (r s) ω) μ)
    {p : AuditPost n S T Ω (fun s => runOutput (r s))}
    (hp : ∀ s, ZeroOracle μ f L σ η p.history (fun _ => runOutput (r s)) (p.H s))
    {t : ℝ} (ht : 0 < t) :
    (μ {ω | 8 * L * zeroBound n L σ D (initialRadius f L x₀) N +
        3 * (n + 4) * L ^ 2 * initialRadius f L x₀ ^ 2 / (2 * N) +
        24 * (n + 4) * t / T *
          (L * zeroBound n L σ D (initialRadius f L x₀) N +
            (n + 4) * L ^ 2 * initialRadius f L x₀ ^ 2 / N + σ ^ 2) ≤
        ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2}).toReal ≤
        (S + 1) / t + (2 : ℝ) ^ (-(S : ℤ)) := by
  classical
  set d : ℝ := initialRadius f L x₀ with hd
  set B : ℝ := zeroBound n L σ D d N with hB
  have hdnn : 0 ≤ d := by rw [hd]; exact Real.sqrt_nonneg _
  have hBpos : 0 < B := by
    rw [hB]
    unfold zeroBound
    have hL : 0 < L := hf.1
    have h1 : 0 ≤ 12 * (n + 4) * L * d ^ 2 / N := by positivity
    have h2 : 0 < 4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D) := by
      apply mul_pos
      · positivity
      · positivity
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsmall : 2 * η ^ 2 * (n + 4 : ℝ) ^ 2 * N ≤ d ^ 2 := by
    have h := audit_zero_eta_sq hN hη hdnn heta
    rwa [hd] at h
  have hb (s : Fin S) : (∫ ω, ‖gradient f (runOutput (r s) ω)‖ ^ 2 ∂μ) ≤ L * B := by
    have heta' : η ≤ initialRadius f L x₀ / ((n + 4) * Real.sqrt (2 * N)) := by
      rw [hd] at heta
      exact heta
    have h7 := (prove_claim_7 n N hn hN Ω μ f L σ D η x₀ hf hσ hD hη heta'
      (r s) (hr s).1 (hr s).2).1
    have hL := hf.1
    have hmul := mul_le_mul_of_nonneg_left h7 (le_of_lt hL)
    rw [one_div, ← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at hmul
    rw [← hd, ← hB] at hmul
    exact hmul
  have hg_run (s : Fin S) : MemLp (fun ω => gradient f (runOutput (r s) ω)) 2 μ := by
    have hmeas : Measurable (fun ω => runOutput (r s) ω) :=
      (measurable_from_prod_countable_right
        (f := fun z : Fin N × Ω => (r s).X z.1 z.2)
        (fun k => ((r s).adapted k).mono ((r s).subordinate k) |>.measurable)).comp
          ((r s).measurableR.prodMk measurable_id)
    exact (memLp_two_iff_integrable_sq_norm
      ((audit_gradient_continuous hf).measurable.comp hmeas).aestronglyMeasurable).2 (hr s).1.2.1
  let DN : ℝ := 2 * (n + 4 : ℝ) * (L * B + σ ^ 2) + (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N
  have hDNpos : 0 < DN := by
    dsimp only [DN]
    have h1 : 0 < L * B := mul_pos hf.1 hBpos
    have h2 : 0 < L * B + σ ^ 2 := by nlinarith [sq_nonneg σ]
    have h3 : 0 ≤ (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N := by positivity
    nlinarith [h2]
  let c : Fin S → Ω → AuditE n := fun s => runOutput (r s)
  let A : Fin S → Set Ω := fun s => {ω | 2 * L * B ≤ ‖gradient f (c s ω)‖ ^ 2}
  let E : Fin S → Set Ω := fun s => {ω | t * (DN / T) ≤
    ‖(1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient (gaussianSmooth f η) (c s ω))‖ ^ 2}
  have hA (s : Fin S) : (μ (A s)).toReal ≤ 1 / 2 := by
    have := audit_markov_sq (hg_run s) (mul_pos hf.1 hBpos) (by norm_num : (0 : ℝ) < 2) (hb s)
    simpa [A, c, mul_assoc] using this
  have hE (s : Fin S) : (μ (E s)).toReal ≤ 1 / t := by
    have h := z_tail (B := B) p s hN hT hf hη (hg_run s) (hp s) (hb s) hBpos hsmall ht
    simpa [E, c, DN] using h
  have hint : (μ (⋂ s, A s)).toReal ≤ (2 : ℝ) ^ (-(S : ℤ)) := by
    have hgc := audit_gradient_continuous hf
    have hh := hind.measure_inter_preimage_eq_mul Finset.univ
      (sets := fun _ => {x | 2 * L * B ≤ ‖gradient f x‖ ^ 2})
      (fun _ _ => isClosed_le continuous_const (hgc.norm.pow 2) |>.measurableSet)
    simp only [Finset.mem_univ, Set.iInter_true] at hh
    change μ (⋂ s, A s) = ∏ s, μ (A s) at hh
    rw [hh, ENNReal.toReal_prod]
    calc
      _ ≤ ∏ _ : Fin S, (1 / 2 : ℝ) := Finset.prod_le_prod₀
        (fun _ _ => ENNReal.toReal_nonneg) (fun s _ => hA s)
      _ = (2 : ℝ) ^ (-(S : ℤ)) := by simp [zpow_neg, zpow_natCast]
  have hbias (s : Fin S) (ω : Ω) :
      ‖gradient (gaussianSmooth f η) (c s ω) - gradient f (c s ω)‖ ^ 2 ≤
        (n + 4 : ℝ) * L ^ 2 * d ^ 2 / (8 * N) := by
    have h1 := audit_gaussian_gradient_bias hf hη (c s ω)
    have hn3 : (0 : ℝ) ≤ n + 3 := by positivity
    have hp : ((n + 3 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (n + 3 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn3]
      norm_num
    have hsq := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ η / 2 * L * (n + 3 : ℝ) ^ (3 / 2 : ℝ) from
      mul_nonneg (mul_nonneg (div_nonneg hη.le (by norm_num)) hf.1.le) (Real.rpow_nonneg hn3 _))).2 h1
    rw [mul_pow, mul_pow, div_pow, hp] at hsq
    norm_num at hsq
    have hq : η ^ 2 * (n + 4 : ℝ) ^ 2 ≤ d ^ 2 / (2 * N) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * N)]
      nlinarith [hsmall]
    have hc : (n + 3 : ℝ) ^ 3 ≤ (n + 4 : ℝ) ^ 3 := by
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [sq_nonneg (n : ℝ)]
    calc ‖gradient (gaussianSmooth f η) (c s ω) - gradient f (c s ω)‖ ^ 2
        ≤ η ^ 2 / 4 * L ^ 2 * (n + 3 : ℝ) ^ 3 := hsq
      _ ≤ η ^ 2 / 4 * L ^ 2 * (n + 4 : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (n + 4 : ℝ) * L ^ 2 * (η ^ 2 * (n + 4 : ℝ) ^ 2) / 4 := by ring
      _ ≤ (n + 4 : ℝ) * L ^ 2 * (d ^ 2 / (2 * N)) / 4 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (n + 4 : ℝ) * L ^ 2 * d ^ 2 / (8 * N) := by
          field_simp
          ring
  have hsub : {ω | 8 * L * B +
        3 * (n + 4) * L ^ 2 * d ^ 2 / (2 * N) +
        24 * (n + 4) * t / T *
          (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) ≤
        ‖gradient f (c (p.selected ω) ω)‖ ^ 2} ⊆
      (⋂ s, A s) ∪ (⋃ s, E s) := by
    intro ω hω
    by_contra hh
    have hna : ω ∉ ⋂ s, A s := fun h => hh (Or.inl h)
    have hne : ∀ s, ω ∉ E s := fun s h => hh (Or.inr (Set.mem_iUnion.2 ⟨s, h⟩))
    simp only [Set.mem_iInter, not_forall] at hna
    obtain ⟨j, hj⟩ := hna
    have hj' : ‖gradient f (c j ω)‖ ^ 2 < 2 * L * B := lt_of_not_ge hj
    have hei (s : Fin S) :
        ‖(1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient (gaussianSmooth f η) (c s ω))‖ ^ 2 ≤
          t * (DN / T) := by
      have h := hne s
      simp only [E, Set.mem_setOf_eq] at h
      exact le_of_lt (lt_of_not_ge h)
    have hsel_aux (s : Fin S) :
        ‖(1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω)‖ ^ 2 ≤
          2 * (t * (DN / T)) + (n + 4 : ℝ) * L ^ 2 * d ^ 2 / (4 * N) := by
      have h := audit_norm_add_sq_le
        ((1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient (gaussianSmooth f η) (c s ω)))
        (gradient (gaussianSmooth f η) (c s ω) - gradient f (c s ω))
      have hTne : (T : ℝ) ≠ 0 := by positivity
      have heq1 : (1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient (gaussianSmooth f η) (c s ω)) =
          (1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient (gaussianSmooth f η) (c s ω) := by
        rw [Finset.sum_sub_distrib, smul_sub]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel hTne, one_smul]
      have heq : ((1 / (T : ℝ)) • ∑ k, (p.H s k ω - gradient (gaussianSmooth f η) (c s ω))) +
          (gradient (gaussianSmooth f η) (c s ω) - gradient f (c s ω)) =
            (1 / (T : ℝ)) • ∑ k, p.H s k ω - gradient f (c s ω) := by
        rw [heq1]
        abel
      have hA8 : (n + 4 : ℝ) * L ^ 2 * d ^ 2 / (8 * N) = ((n + 4) * L ^ 2 * d ^ 2 / N) / 8 := by ring
      have hA4 : (n + 4 : ℝ) * L ^ 2 * d ^ 2 / (4 * N) = ((n + 4) * L ^ 2 * d ^ 2 / N) / 4 := by ring
      rw [heq] at h
      nlinarith [h, hei s, hbias s ω, hA8, hA4]
    have hsel := audit_selection_bound (fun s => gradient f (c s ω))
      (fun s => (1 / (T : ℝ)) • ∑ k, p.H s k ω) (p.selected ω) j
      (p.minimizes ω j) (hsel_aux (p.selected ω)) (hsel_aux j)
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have htheta : 8 * L * B + 12 * (t * (DN / T)) + 3 * (n + 4 : ℝ) * L ^ 2 * d ^ 2 / (2 * N) ≤
        8 * L * B + 3 * (n + 4) * L ^ 2 * d ^ 2 / (2 * N) +
          24 * (n + 4) * t / T * (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) := by
      have hdiff : 12 * (t * (DN / T)) ≤
          24 * (n + 4) * t / T * (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) := by
        dsimp only [DN]
        have core : 12 * t * (2 * (n + 4 : ℝ) * (L * B + σ ^ 2) + (n + 4) * L ^ 2 * d ^ 2 / N) ≤
            24 * (n + 4) * t * (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) := by
          have hz : 0 ≤ t * ((n + 4 : ℝ) * L ^ 2 * d ^ 2 / N) := by positivity
          have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          nlinarith [mul_nonneg hn' hz]
        have hscaled := div_le_div_of_nonneg_right core hTpos.le
        calc 12 * (t * ((2 * (n + 4) * (L * B + σ ^ 2) + (n + 4) * L ^ 2 * d ^ 2 / N) / T))
            = 12 * t * (2 * (n + 4) * (L * B + σ ^ 2) + (n + 4) * L ^ 2 * d ^ 2 / N) / T := by ring
          _ ≤ 24 * (n + 4) * t * (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) / T := hscaled
          _ = 24 * (n + 4) * t / T * (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) := by ring
      linarith
    have hgoal : ‖gradient f (c (p.selected ω) ω)‖ ^ 2 <
        8 * L * B + 12 * (t * (DN / T)) + 3 * (n + 4 : ℝ) * L ^ 2 * d ^ 2 / (2 * N) := by
      have h4 : 4 * ‖gradient f (c j ω)‖ ^ 2 < 4 * (2 * L * B) := by nlinarith [hj']
      have hmid : ‖gradient f (c (p.selected ω) ω)‖ ^ 2 <
          8 * L * B + 12 * (t * (DN / T)) + 6 * ((n + 4 : ℝ) * L ^ 2 * d ^ 2 / (4 * N)) := by
        nlinarith [hsel, h4]
      have hA2 : 6 * ((n + 4 : ℝ) * L ^ 2 * d ^ 2 / (4 * N)) = 3 * (n + 4) * L ^ 2 * d ^ 2 / (2 * N) := by ring
      linarith [hmid, hA2]
    exact (not_lt_of_ge hω) (lt_of_lt_of_le hgoal htheta)
  have hh := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le (μ := μ) (⋂ s, A s) (⋃ s, E s))
  have hu := measureReal_iUnion_fintype_le (μ := μ) E
  have hsum : (∑ s, (μ (E s)).toReal) ≤ (S : ℝ) / t := by
    calc
      _ ≤ ∑ _ : Fin S, 1 / t := Finset.sum_le_sum (fun s _ => hE s)
      _ = _ := by simp [div_eq_mul_inv]
  simp only [measureReal_def] at hh hu
  have hinc : (S : ℝ) / t ≤ (S + 1 : ℝ) / t := by
    apply div_le_div_of_nonneg_right _ ht.le
    exact_mod_cast Nat.le_succ S
  linarith

lemma z_arith {X Y q σ ε M : ℝ} (hX : X ≤ ε / 432) (hY : Y ≤ ε / 18)
    (hY2 : 64 * σ ^ 2 * X ≤ Y ^ 2) (hM : M = max 1 (6 * σ ^ 2 / ε))
    (hqM : q * M ≤ 1) (hq0 : 0 ≤ q) (hX0 : 0 < X) (hY0 : 0 ≤ Y) (hε : 0 < ε) :
    195 / 2 * X + 8 * Y + q * (26 * X + 2 * Y + 2 * σ ^ 2) ≤ ε := by
  have hM1 : 1 ≤ M := by rw [hM]; exact le_max_left _ _
  by_cases hcase : 6 * σ ^ 2 ≤ ε
  · have hMe : M = 1 := by
      rw [hM, max_eq_left (by rw [div_le_one hε]; exact hcase)]
    have hq1 : q ≤ 1 := by nlinarith [hqM, hMe]
    have hmid : 247 / 2 * X + 10 * Y + 2 * σ ^ 2 ≤ ε := by
      nlinarith [hX, hY, hY2, hcase, hX0, hY0, hε]
    have hq2 : q * (26 * X + 2 * Y + 2 * σ ^ 2) ≤ 26 * X + 2 * Y + 2 * σ ^ 2 :=
      mul_le_of_le_one_left (by positivity) hq1
    linarith [hmid, hq2]
  · have hMe : M = 6 * σ ^ 2 / ε := by
      rw [hM, max_eq_right (by rw [le_div_iff₀ hε]; linarith)]
    have hqσ : 6 * q * σ ^ 2 ≤ ε := by
      have h := hqM
      rw [hMe] at h
      rw [show q * (6 * σ ^ 2 / ε) = 6 * q * σ ^ 2 / ε by ring] at h
      rwa [div_le_one hε] at h
    have hq1 : q ≤ 1 := by nlinarith [hqM, hM1]
    have h1 : q * X ≤ X := by nlinarith [hq1, hX0]
    have h2 : q * Y ≤ Y := by nlinarith [hq1, hY0]
    have hq2 : q * (26 * X + 2 * Y + 2 * σ ^ 2) ≤ 26 * X + 2 * Y + ε / 3 := by
      nlinarith [h1, h2, hqσ]
    have hX' : X ≤ ε / 3456 := by nlinarith [hX, hY, hY2, not_le.1 hcase, hε]
    have hmid : 247 / 2 * X + 10 * Y + ε / 3 ≤ ε := by nlinarith [hX', hY, hε]
    linarith [hmid, hq2]

lemma z_success {n N S T : ℕ} {Ω : Type} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : AuditE n → ℝ} {L σ D η : ℝ} {x₀ : AuditE n}
    (hn : 0 < n) (hN : 0 < N) (hS : 0 < S) (hT : 0 < T)
    (hf : SmoothObjective f L) (hσ : 0 < σ) (hD : 0 < D) (hη : 0 < η)
    (heta : η ≤ initialRadius f L x₀ / ((n + 4) * Real.sqrt (2 * N)))
    {r : Fin S → AuditRun n N Ω μ x₀ (fun _ => zeroStep n L σ D N)
      (zeroWeight n L (fun _ => zeroStep n L σ D N))}
    (hr : ∀ s, RunIntegrable μ f (r s) ∧
      ZeroOracle μ f L σ η (r s).history (fun k => (r s).X k.val) (r s).H)
    (hind : iIndepFun (fun s ω => runOutput (r s) ω) μ)
    {p : AuditPost n S T Ω (fun s => runOutput (r s))}
    (hp : ∀ s, ZeroOracle μ f L σ η p.history (fun _ => runOutput (r s)) (p.H s))
    {ε Λ : ℝ} (hε : 0 < ε) (hΛ : 0 < Λ) (hΛ1 : Λ < 1)
    (hSc : S = runCount Λ)
    (hNc : N = zeroIterations n L σ D (initialRadius f L x₀) ε)
    (hTc : T = zeroSamples n S σ ε Λ) :
    success μ f p ε Λ ∧
      ∀ ω, 2 * (∑ s, (((r s).R ω).val + 1 + T)) ≤ 2 * S * (N + T) := by
  constructor
  · classical
    change 1 - Λ ≤ (μ {ω | ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2 ≤ ε}).toReal
    set d : ℝ := initialRadius f L x₀ with hd
    set B : ℝ := zeroBound n L σ D d N with hB
    have hdnn : 0 ≤ d := by rw [hd]; exact Real.sqrt_nonneg _
    have hLpos : 0 < L := hf.1
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hsmall : 2 * η ^ 2 * (n + 4 : ℝ) ^ 2 * N ≤ d ^ 2 := by
      have h := audit_zero_eta_sq hN hη hdnn heta
      rwa [hd] at h
    have hdpos : 0 < d := by
      have hpos : (0:ℝ) < 2 * η ^ 2 * (n + 4 : ℝ) ^ 2 * N := by positivity
      have hd2 : 0 < d ^ 2 := lt_of_lt_of_le hpos hsmall
      nlinarith [hd2, hdnn]
    have hBpos : 0 < B := by
      rw [hB]
      unfold zeroBound
      have h1 : 0 ≤ 12 * (n + 4) * L * d ^ 2 / N := by positivity
      have h2 : 0 < 4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D) := by
        apply mul_pos
        · positivity
        · positivity
      linarith
    set lam : ℝ := 2 * (S + 1) / Λ with hlam
    have hlampos : 0 < lam := by rw [hlam]; positivity
    have heta' : η ≤ initialRadius f L x₀ / ((n + 4) * Real.sqrt (2 * N)) := heta
    have htail := z_tail_bound hn hN hS hT hf hσ hD hη heta' hr hind hp (t := lam) hlampos
    have hceil : max (12 * (n + 4) * (6 * L * d) ^ 2 / ε)
        ((72 * L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ / ε) ^ 2) ≤ (N : ℝ) := by
      rw [hNc]
      exact Nat.le_ceil _
    have hX : (n + 4 : ℝ) * L ^ 2 * d ^ 2 / N ≤ ε / 432 := by
      have hN1 : 12 * (n + 4) * (6 * L * d) ^ 2 / ε ≤ (N : ℝ) := (le_max_left _ _).trans hceil
      have h1 : 432 * (n + 4 : ℝ) * L ^ 2 * d ^ 2 / ε ≤ (N : ℝ) := by
        convert hN1 using 1 <;> ring
      rw [div_le_iff₀ hε] at h1
      rw [div_le_iff₀ hNpos]
      nlinarith [h1]
    have hY : L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D)) ≤ ε / 18 := by
      have hN2 : (72 * L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ / ε) ^ 2 ≤ (N : ℝ) :=
        (le_max_right _ _).trans hceil
      have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hNpos
      have hp0 : (0 : ℝ) ≤ 72 * L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ / ε := by
        have h1 : (0:ℝ) < L := hLpos
        have h2 : (0:ℝ) < D + d ^ 2 / D := by positivity
        positivity
      have hroot : 72 * L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ / ε ≤ Real.sqrt N := by
        calc 72 * L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ / ε
            ≤ Real.sqrt ((72 * L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ / ε) ^ 2) :=
              (Real.sqrt_sq hp0).ge
          _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hN2
      have hye : L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D)) =
          4 * (L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ) / Real.sqrt N := by ring
      rw [hye, div_le_iff₀ hs]
      have hmul : 72 * L * Real.sqrt (n + 4) * (D + d ^ 2 / D) * σ ≤ Real.sqrt N * ε := by
        have h := mul_le_mul_of_nonneg_right hroot hε.le
        rwa [div_mul_cancel₀ _ hε.ne'] at h
      nlinarith [hmul]
    have hY2 : 64 * σ ^ 2 * ((n + 4) * L ^ 2 * d ^ 2 / N) ≤
        (L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D))) ^ 2 := by
      have hAM : 4 * d ^ 2 ≤ (D + d ^ 2 / D) ^ 2 := by
        have h3 : D * (d ^ 2 / D) = d ^ 2 := by field_simp
        nlinarith [sq_nonneg (D - d ^ 2 / D), hD.le, hdnn, h3]
      have hpos : 0 ≤ 16 * σ ^ 2 * (n + 4 : ℝ) * L ^ 2 / N := by positivity
      have hsq : Real.sqrt (n + 4) ^ 2 = (n + 4 : ℝ) := Real.sq_sqrt (by positivity)
      have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      calc 64 * σ ^ 2 * ((n + 4) * L ^ 2 * d ^ 2 / N)
          = 16 * σ ^ 2 * (n + 4 : ℝ) * L ^ 2 / N * (4 * d ^ 2) := by ring
        _ ≤ 16 * σ ^ 2 * (n + 4 : ℝ) * L ^ 2 / N * (D + d ^ 2 / D) ^ 2 :=
            mul_le_mul_of_nonneg_left hAM hpos
        _ = (L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D))) ^ 2 := by
            have hsd : (Real.sqrt (n + 4) / Real.sqrt N) ^ 2 = (n + 4) / N := by
              rw [div_pow, hsq, hsqN]
            calc 16 * σ ^ 2 * (n + 4 : ℝ) * L ^ 2 / N * (D + d ^ 2 / D) ^ 2
                = 16 * L ^ 2 * σ ^ 2 * (D + d ^ 2 / D) ^ 2 *
                    (Real.sqrt (n + 4) / Real.sqrt N) ^ 2 := by rw [hsd]; ring
              _ = (L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D))) ^ 2 := by ring
    have hqM : (24 * (n + 4) * (S + 1) / (Λ * T)) * max 1 (6 * σ ^ 2 / ε) ≤ 1 := by
      have hT0 : 24 * (n + 4) * (S + 1) / Λ * max 1 (6 * σ ^ 2 / ε) ≤ (T : ℝ) := by
        rw [hTc]
        exact Nat.le_ceil _
      have h1 : 24 * (n + 4 : ℝ) * (S + 1) * max 1 (6 * σ ^ 2 / ε) ≤ Λ * T := by
        have h2 := mul_le_mul_of_nonneg_left hT0 hΛ.le
        field_simp at h2
        linarith [h2]
      rw [show (24 * (n + 4) * (S + 1) / (Λ * T)) * max 1 (6 * σ ^ 2 / ε) =
          (24 * (n + 4) * (S + 1) * max 1 (6 * σ ^ 2 / ε)) / (Λ * T) by ring]
      rw [div_le_one (by positivity)]
      exact h1
    set q : ℝ := 24 * (n + 4) * (S + 1) / (Λ * T) with hq
    have harith := z_arith (X := (n + 4) * L ^ 2 * d ^ 2 / N)
      (Y := L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D)))
      (q := q) (σ := σ) (ε := ε)
      (M := max 1 (6 * σ ^ 2 / ε)) hX hY hY2 rfl hqM (by positivity) (by positivity)
      (by have h1 : (0:ℝ) < (n + 4) := by positivity
          have h2 : (0:ℝ) < 4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D) := by
            apply mul_pos
            · positivity
            · positivity
          positivity) hε
    have hLB : L * B = 12 * ((n + 4) * L ^ 2 * d ^ 2 / N) +
        L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D)) := by
      rw [hB]
      unfold zeroBound
      ring
    have hqeq : 24 * (n + 4) * lam / T = 2 * q := by
      rw [hlam]
      rw [show q = 24 * (n + 4) * (S + 1) / (Λ * T) from rfl]
      ring
    have hθ : 8 * L * B + 3 * (n + 4) * L ^ 2 * d ^ 2 / (2 * N) +
        24 * (n + 4) * lam / T * (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) ≤ ε := by
      have h1 : 8 * L * B = 96 * ((n + 4) * L ^ 2 * d ^ 2 / N) +
          8 * (L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D))) := by
        have h : 8 * L * B = 8 * (L * B) := by ring
        rw [h, hLB]
        ring
      have h2 : 24 * (n + 4) * lam / T * (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) =
          2 * q * (13 * ((n + 4) * L ^ 2 * d ^ 2 / N) +
            (L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D))) + σ ^ 2) := by
        rw [hqeq]
        have h : L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2 =
            13 * ((n + 4) * L ^ 2 * d ^ 2 / N) +
              (L * (4 * σ * Real.sqrt (n + 4) / Real.sqrt N * (D + d ^ 2 / D))) + σ ^ 2 := by
          rw [hLB]
          ring
        rw [h]
      have h3 : 3 * (n + 4) * L ^ 2 * d ^ 2 / (2 * N) =
          3 / 2 * ((n + 4) * L ^ 2 * d ^ 2 / N) := by ring
      rw [h1, h2, h3]
      linarith [harith]
    let A : Set Ω := {ω | ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2 ≤ ε}
    have hmono : Aᶜ ⊆ {ω | 8 * L * B + 3 * (n + 4) * L ^ 2 * d ^ 2 / (2 * N) +
        24 * (n + 4) * lam / T * (L * B + (n + 4) * L ^ 2 * d ^ 2 / N + σ ^ 2) ≤
        ‖gradient f (runOutput (r (p.selected ω)) ω)‖ ^ 2} := by
      intro ω hω
      exact hθ.trans (le_of_lt (lt_of_not_ge hω))
    have hmeasm : MeasurableSet A := by
      have hc : Measurable (fun ω => runOutput (r (p.selected ω)) ω) :=
        (measurable_from_prod_countable_right
          (f := fun z : Fin S × Ω => runOutput (r z.1) z.2)
          (fun s => ((p.knownCandidate s 0).mono (p.subordinate 0)).measurable)).comp
            (p.measurableSelected.prodMk (measurable_id : Measurable (fun ω : Ω => ω)))
      exact measurableSet_le
        ((audit_gradient_continuous hf).measurable.comp hc |>.norm.pow_const 2) measurable_const
    have hcomp := measureReal_add_measureReal_compl (μ := μ) hmeasm
    have hbound := (measureReal_mono (μ := μ) hmono).trans htail
    simp only [measureReal_def] at hbound hcomp
    have hfin : (S + 1 : ℝ) / lam + (2 : ℝ) ^ (-(S : ℤ)) ≤ Λ := by
      rw [hlam]
      have hS1 : (S + 1 : ℝ) ≠ 0 := by positivity
      have heq : (S + 1 : ℝ) / (2 * (S + 1) / Λ) = Λ / 2 := by
        field_simp
      rw [heq]
      have hcnt : (2 : ℝ) ^ (-(S : ℤ)) ≤ Λ / 2 := by
        rw [hSc]
        exact audit_runCount_bound hΛ
      linarith
    simp only [measure_univ, ENNReal.toReal_one] at hcomp
    linarith [hbound, hfin, hcomp]
  · intro ω
    have h := first_call_budget (fun s => (r s).R ω) T
    calc 2 * (∑ s, (((r s).R ω).val + 1 + T)) ≤ 2 * (S * (N + T)) := Nat.mul_le_mul_left 2 h
      _ = 2 * S * (N + T) := by ring

theorem prove_claim_8 : Audit.A3872.claim_8 := by
  intro n N S T hn hN hS hT Ω m μ hμ f L σ D η x₀ hf hσ hD hη heta r hr hind p hp
  constructor
  · intro t ht
    exact z_tail_bound hn hN hS hT hf hσ hD hη heta hr hind hp (t := t) ht
  · intro ε Λ hε hΛ hΛ1 hSc hNc hTc
    exact z_success hn hN hS hT hf hσ hD hη heta hr hind hp hε hΛ hΛ1 hSc hNc hTc

end Sub.S7406
