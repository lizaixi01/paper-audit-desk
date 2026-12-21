import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9129

-- AUTO-BUNDLED BY scripts/lean_bundle.py (chunks=13, max_chunk=749, total_lines=8048)

-- === MODULE: M00_Defs.lean ===
open MeasureTheory ProbabilityTheory BigOperators Finset Set
open scoped ENNReal NNReal Topology

-- =========================================================================
-- Part 1: Core distributions, CDFs, KL divergence, and Thompson Sampling
-- =========================================================================

/-- Binomial probability mass function for parameters n, p at integer k. -/
noncomputable def binomPMF (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- Binomial cumulative distribution function `F^B_{n,p}(x) = P(Bin(n,p) <= x)`. -/
noncomputable def binomCDF (n : ℕ) (p x : ℝ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ x), binomPMF n p k

/-- Upper tail of Binomial distribution `P(Bin(n,p) >= m)`. -/
noncomputable def binomTailGe (n : ℕ) (p : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => m ≤ k), binomPMF n p k

/-- Predicate that integer `m` is a median of `Binomial(n, p)`. -/
def isBinomMedian (n : ℕ) (p : ℝ) (m : ℕ) : Prop :=
  (1 : ℝ) / 2 ≤ binomCDF n p (m : ℝ) ∧ (1 : ℝ) / 2 ≤ binomTailGe n p m

/-- Beta cumulative distribution function `F^{beta}_{α,β}(y) = P(Beta(α,β) <= y)`. -/
noncomputable def betaCDF (α β : ℕ) (y : ℝ) : ℝ :=
  (betaMeasure (α : ℝ) (β : ℝ)).real (Set.Iic y)

/-- Bernoulli KL divergence `D(y || μ) = y ln(y/μ) + (1-y) ln((1-y)/(1-μ))`. -/
noncomputable def bernoulliKL (y μ : ℝ) : ℝ :=
  y * Real.log (y / μ) + (1 - y) * Real.log ((1 - y) / (1 - μ))

/-- Extended expectation in `ℝ≥0∞` of geometric waiting time `X(j, s, y)`
    (number of independent `Beta(s+1, j-s+1)` trials strictly before exceeding `y`). -/
noncomputable def geomTrialsExpENN (j s : ℕ) (y : ℝ) : ℝ≥0∞ :=
  let q := betaCDF (s + 1) (j - s + 1) y
  (∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (q ^ k * (1 - q))) +
    if 1 ≤ q then ⊤ else 0

/-- Real expectation of truncated geometric waiting time `E[min{X(j, s, y), T}]`. -/
noncomputable def geomTrialsTruncExp (j s : ℕ) (y : ℝ) (T : ℕ) : ℝ :=
  let q := betaCDF (s + 1) (j - s + 1) y
  ∑ m ∈ Finset.range T, q ^ (m + 1)

/-- `s(j)`-weighted average of `E[min{X(j, s(j), y), T}]` over `s(j) ~ Binomial(j, μ₁)`. -/
noncomputable def avgGeomTruncExp (j : ℕ) (μ₁ y : ℝ) (T : ℕ) : ℝ :=
  ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s * geomTrialsTruncExp j s y T

/-- Argmax over `Fin N` (breaking ties by smaller index). -/
noncomputable def argmaxFin {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) : Fin N :=
  Fin.foldl N (fun best i => if θ best < θ i then i else best) ⟨0, hN⟩

/-- Reward tape space for `N` arms and tape length `M`. -/
abbrev tsRewardSpace (N M : ℕ) := Fin N → Fin M → Bool

/-- Beta sample tape space for `N` arms and horizon `T`. -/
abbrev tsBetaSpace (N T : ℕ) := Fin T → Fin N → Fin (T + 1) → Fin (T + 1) → ℝ

/-- Combined probability space for Bernoulli Thompson Sampling with horizon `T` and tape `M`. -/
abbrev tsSpace (N T M : ℕ) := tsRewardSpace N M × tsBetaSpace N T

/-- Product Bernoulli reward tape measure. -/
noncomputable def rewardTapeMeasure (N M : ℕ) (μ : Fin N → unitInterval) :
    Measure (tsRewardSpace N M) :=
  Measure.pi fun i => Measure.pi fun _ => bernoulliMeasure true false (μ i)

/-- Product Beta posterior sample tape measure. -/
noncomputable def betaTapeMeasure (N T : ℕ) : Measure (tsBetaSpace N T) :=
  Measure.pi fun _ => Measure.pi fun _ => Measure.pi fun s => Measure.pi fun f =>
    betaMeasure ((s.val : ℝ) + 1) ((f.val : ℝ) + 1)

/-- Joint product measure for Bernoulli Thompson Sampling. -/
noncomputable def tsMeasure (N T M : ℕ) (μ : Fin N → unitInterval) :
    Measure (tsSpace N T M) :=
  (rewardTapeMeasure N M μ).prod (betaTapeMeasure N T)

/-- Execution state: pair S, F counting successes and failures per arm so far. -/
abbrev tsState (N : ℕ) := (Fin N → ℕ) × (Fin N → ℕ)

/-- Chosen arm at state `st` and time step `t`. -/
noncomputable def tsChoose {N T M : ℕ} (hN : 0 < N) (ω : tsSpace N T M)
    (t : Fin T) (st : tsState N) : Fin N :=
  argmaxFin hN (fun i =>
    ω.2 t i ⟨min (st.1 i) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
            ⟨min (st.2 i) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

/-- Single step transition of Thompson Sampling on the latent tapes. -/
noncomputable def tsStep {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (t : Fin T) (st : tsState N) : tsState N :=
  let i := tsChoose hN ω t st
  let idx : Fin M := ⟨min (st.1 i + st.2 i) (M - 1), by have := t.isLt; omega⟩
  if ω.1 i idx then
    (Function.update st.1 i (st.1 i + 1), st.2)
  else
    (st.1, Function.update st.2 i (st.2 i + 1))

/-- State S(t), F(t) right before time step t (t = 0, ..., T). -/
noncomputable def tsStateAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M) :
    ℕ → tsState N
  | 0 => (fun _ => 0, fun _ => 0)
  | t + 1 =>
    if ht : t < T then tsStep hN hM ω ⟨t, ht⟩ (tsStateAt hN hM ω t)
    else tsStateAt hN hM ω t

/-- Number of successes `S_i(t)` observed for arm `i` before step `t`. -/
noncomputable def tsSuccAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) (t : ℕ) : ℕ :=
  (tsStateAt hN hM ω t).1 i

/-- Number of failures `F_i(t)` observed for arm `i` before step `t`. -/
noncomputable def tsFailAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) (t : ℕ) : ℕ :=
  (tsStateAt hN hM ω t).2 i

/-- Number of plays `k_i(t)` of arm `i` before step `t`. -/
noncomputable def tsPlaysAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) (t : ℕ) : ℕ :=
  tsSuccAt hN hM ω i t + tsFailAt hN hM ω i t

/-- Sampled posterior parameter `θ_i(t)` drawn for arm `i` at step `t`. -/
noncomputable def tsThetaAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) (t : Fin T) : ℝ :=
  let st := tsStateAt hN hM ω t.val
  ω.2 t i ⟨min (st.1 i) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
          ⟨min (st.2 i) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

/-- Arm played at step `t`. -/
noncomputable def tsArmAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (t : Fin T) : Fin N :=
  tsChoose hN ω t (tsStateAt hN hM ω t.val)

/-- Success count `s(j)` in the first `j` plays of the optimal arm `0` on the reward tape. -/
noncomputable def tsSuccFirst {N T M j : ℕ} (hN : 0 < N) (hM : j ≤ M) (ω : tsSpace N T M) : ℕ :=
  ∑ m ∈ Finset.range j, if hm : m < j then (if ω.1 ⟨0, hN⟩ ⟨m, by omega⟩ then 1 else 0) else 0

/-- Saturation threshold `L_i = 24 ln T / Δ_i^2`. -/
noncomputable def tsThreshold (T : ℕ) (Δ : ℝ) : ℝ :=
  24 * Real.log (T : ℝ) / Δ ^ 2

/-- Suboptimal arm `i` belongs to saturated set `C(t)` iff `i ≠ 0` and `k_i(t) >= L_i`. -/
def tsInSaturated {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (μ : Fin N → unitInterval)
    (ω : tsSpace N T M) (t : ℕ) (i : Fin N) : Prop :=
  i ≠ ⟨0, hN⟩ ∧ tsThreshold T ((μ ⟨0, hN⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt hN hM ω i t : ℝ)

/-- Two-armed concentration event `E_2(t)`. -/
def tsEventE2 {T : ℕ} (μ : Fin 2 → unitInterval) (t : Fin T) : Set (tsSpace 2 T T) :=
  let Δ := (μ 0 : ℝ) - (μ 1 : ℝ)
  {ω | tsThetaAt (by omega) le_rfl ω 1 t ≤ (μ 1 : ℝ) + Δ / 2 ∨
       (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ) < tsThreshold T Δ}

/-- `N`-armed concentration event `E(t)`. -/
def tsEventE {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (μ : Fin N → unitInterval)
    (t : Fin T) : Set (tsSpace N T M) :=
  {ω | ∀ i : Fin N, tsInSaturated hN hM μ ω t.val i →
        (μ i : ℝ) - ((μ ⟨0, hN⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt hN hM ω i t ∧
        tsThetaAt hN hM ω i t ≤ (μ i : ℝ) + ((μ ⟨0, hN⟩ : ℝ) - (μ i : ℝ)) / 2}

/-- Event `M(t)` in the `N`-armed analysis: `θ_0(t) > max_{i ∈ C(t)} (μ_i + Δ_i/2)`,
    holding trivially when `C(t)` is empty. -/
def tsEventM {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (ω : tsSpace N T T) (t : Fin T) : Prop :=
  ∀ i : Fin N, tsInSaturated hN le_rfl μ ω t.val i →
    (μ i : ℝ) + ((μ ⟨0, hN⟩ : ℝ) - (μ i : ℝ)) / 2 < tsThetaAt hN le_rfl ω ⟨0, hN⟩ t

/-- Whether time step t belongs to interval I_j (strictly between the j-th and j+1-th
    plays of arm 0, equivalently k_0(t) = j and arm 0 is not played at step t). -/
def tsInInterval {N T : ℕ} (hN : 0 < N) (ω : tsSpace N T T) (j : ℕ) (t : Fin T) : Prop :=
  tsPlaysAt hN le_rfl ω ⟨0, hN⟩ t.val = j ∧ tsArmAt hN le_rfl ω t ≠ ⟨0, hN⟩

/-- Index `ℓ` (0-based) of occurrences of `M` in `I_j` strictly before time step `t`. -/
noncomputable def tsMCountBefore {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (ω : tsSpace N T T) (j : ℕ) (t : Fin T) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset (Fin T)).filter
    (fun s => s.val < t.val ∧ tsInInterval hN ω j s ∧ tsEventM hN μ ω s)).card

/-- Total count `γ_j` of occurrences of event `M(t)` in interval `I_j`. -/
noncomputable def tsGamma {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (ω : tsSpace N T T) (j : ℕ) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset (Fin T)).filter
    (fun s => tsInInterval hN ω j s ∧ tsEventM hN μ ω s)).card

/-- Predicate that `a` is the best saturated arm at step `t` (ties broken by smallest index). -/
def tsIsBestSaturated {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (ω : tsSpace N T T) (t : Fin T) (a : Fin N) : Prop :=
  tsInSaturated hN le_rfl μ ω t.val a ∧
  ∀ i : Fin N, tsInSaturated hN le_rfl μ ω t.val i →
    (μ i : ℝ) < (μ a : ℝ) ∨ ((μ i : ℝ) = (μ a : ℝ) ∧ a.val ≤ i.val)

/-- Count `V_j^{ℓ, a}` (with `ℓ : ℕ`, 0-based so paper's `ℓ ∈ {1, ..., γ_j + 1}` corresponds to
    `ℓ ∈ {0, ..., γ_j}`). -/
noncomputable def tsV {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (ω : tsSpace N T T) (j ℓ : ℕ) (a : Fin N) : ℕ :=
  letI := Classical.propDecidable
  ((Finset.univ : Finset (Fin T)).filter (fun t =>
    tsInInterval hN ω j t ∧ ¬ tsEventM hN μ ω t ∧
    tsMCountBefore hN μ ω j t = ℓ ∧ tsIsBestSaturated hN μ ω t a)).card

/-- Elementary discrete conditional expectation `E[Y | S = s]` (0 if `P(S = s) = 0`). -/
noncomputable def discCondExp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → ℕ) (Y : Ω → ℝ) (s : ℕ) : ℝ :=
  if P.real {ω | S ω = s} = 0 then 0
  else (∫ ω in {ω | S ω = s}, Y ω ∂P) / P.real {ω | S ω = s}

/-- Bernoulli Thompson Sampling total regret `R(T) = ∑_{t < T} (μ_0 - μ_{i(t)})`. -/
noncomputable def tsRegret {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (ω : tsSpace N T T) : ℝ :=
  ∑ t : Fin T, ((μ ⟨0, hN⟩ : ℝ) - (μ (tsArmAt hN le_rfl ω t) : ℝ))

/-- Expected total regret for Bernoulli Thompson Sampling. -/
noncomputable def tsRegretExp {N : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval) (T : ℕ) : ℝ :=
  ∫ ω, tsRegret hN μ ω ∂(tsMeasure N T T μ)

/-- Clamp a real number into `unitInterval`. -/
noncomputable def clampUnit (r : ℝ) : unitInterval :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Bernoulli transition kernel mapping reward `r ∈ [0,1]` to `Bernoulli(clamp r)`. -/
noncomputable def bernoulliCoinKernel : Kernel ℝ Bool where
  toFun r := bernoulliMeasure true false (clampUnit r)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have heq : (fun b : ℝ => (bernoulliMeasure true false (clampUnit b)) s) =
        fun b => (if true ∈ s then ENNReal.ofReal (clampUnit b : ℝ) else 0) +
                 (if false ∈ s then ENNReal.ofReal (1 - (clampUnit b : ℝ)) else 0) := by
      ext b
      rw [bernoulliMeasure_apply]
      by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
      · simp only [ht, hf, ↓reduceIte, ← ENNReal.ofReal_add (clampUnit b).2.1 (sub_nonneg.mpr (clampUnit b).2.2),
          add_sub_cancel, ENNReal.ofReal_one]
      · simp only [ht, hf, ↓reduceIte, add_zero]
        exact (ENNReal.ofReal_eq_coe_nnreal (clampUnit b).2.1).symm
      · simp only [ht, hf, ↓reduceIte, zero_add]
        exact (ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (clampUnit b).2.2)).symm
      · simp only [ht, hf, ↓reduceIte, add_zero]
      all_goals exact hs
    rw [heq]
    refine Measurable.add ?_ ?_
    · by_cases ht : true ∈ s
      · simp only [ht, ↓reduceIte]
        exact Measurable.ennreal_ofReal (measurable_const.max (measurable_const.min measurable_id))
      · simp only [ht, ↓reduceIte]; exact measurable_const
    · by_cases hf : false ∈ s
      · simp only [hf, ↓reduceIte]
        exact Measurable.ennreal_ofReal
          (measurable_const.sub (measurable_const.max (measurable_const.min measurable_id)))
      · simp only [hf, ↓reduceIte]; exact measurable_const

instance : IsMarkovKernel bernoulliCoinKernel where
  isProbabilityMeasure r := by
    show IsProbabilityMeasure (bernoulliMeasure true false (clampUnit r))
    infer_instance

/-- Joint step measure for general `[0,1]`-supported reward distribution `ν`
    followed by the Algorithm 2 Bernoulli coin flip. -/
noncomputable def genStepMeasure (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measure (ℝ × Bool) :=
  ν ⊗ₘ bernoulliCoinKernel

/-- Probability space for Algorithm 2 (general `[0,1]`-supported stochastic bandits). -/
abbrev genSpace (N T : ℕ) := (Fin N → Fin T → ℝ × Bool) × tsBetaSpace N T

/-- Joint product measure for Algorithm 2. -/
noncomputable def genMeasure {N : ℕ} (T : ℕ) (ν : Fin N → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (ν i)) : Measure (genSpace N T) :=
  letI := hprob
  haveI : ∀ i : Fin N, IsProbabilityMeasure (genStepMeasure (ν i)) := fun i =>
    letI := hprob i
    ⟨by
      rw [genStepMeasure, Measure.compProd_apply MeasurableSet.univ]
      have h1 : ∀ r : ℝ, bernoulliCoinKernel r Set.univ = 1 := fun r => by
        show (bernoulliMeasure true false (clampUnit r)) Set.univ = 1; exact measure_univ
      simp_rw [Set.preimage_univ, h1, lintegral_one]
      exact (hprob i).measure_univ⟩
  (Measure.pi fun i => Measure.pi fun _ : Fin T => genStepMeasure (ν i)).prod (betaTapeMeasure N T)

/-- Forgetful map from Algorithm 2 space to Bernoulli tape space (drops raw rewards `r̃`). -/
def forgetRaw {N T : ℕ} (ω : genSpace N T) : tsSpace N T T :=
  (fun i m => (ω.1 i m).2, ω.2)

/-- Expected total regret for Algorithm 2 on general `[0,1]`-supported reward laws `ν`. -/
noncomputable def genRegretExp {N : ℕ} (hN : 0 < N) (ν : Fin N → Measure ℝ)
    (hprob : ∀ i, IsProbabilityMeasure (ν i)) (T : ℕ) : ℝ :=
  let μ : Fin N → unitInterval := fun i => clampUnit (∫ x, x ∂(ν i))
  ∫ ω, tsRegret hN μ (forgetRaw ω) ∂(genMeasure T ν hprob)

/-- Mean reward of arm `i` under distribution `ν i`. -/
noncomputable def armMean (ν : Measure ℝ) : ℝ := ∫ x, x ∂ν

-- =========================================================================
-- Part 2: Paper Claims (arXiv:1111.1797)
-- =========================================================================

/-- Theorem 1 (main): For two-armed stochastic bandits with rewards in `[0,1]`,
    Algorithm 2 (Thompson Sampling) has expected regret `O(ln T / Δ + 1 / Δ^3)`.
    Per-instance big-O constants `∃ C > 0, ∃ T₀` live inside the quantifier over
    the bandit instance, matching the paper's footnote definition of big-O. -/
def claim_1 : Prop :=
  ∀ (ν : Fin 2 → Measure ℝ) (hprob : ∀ i, IsProbabilityMeasure (ν i)),
    (∀ i, ν i (Set.Icc (0 : ℝ) 1) = 1) →
    armMean (ν 1) < armMean (ν 0) →
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ,
      ∀ T : ℕ, T₀ ≤ T →
        genRegretExp (by omega) ν hprob T ≤
          C * (Real.log (T : ℝ) / (armMean (ν 0) - armMean (ν 1)) +
               1 / (armMean (ν 0) - armMean (ν 1)) ^ 3)

/-- Theorem 2 (main): For `N`-armed stochastic bandits with rewards in `[0,1]`,
    Algorithm 2 (Thompson Sampling) has expected regret `O((∑_{a≥2} 1/Δ_a^2)^2 ln T)`.
    Per-instance big-O constants `∃ C > 0, ∃ T₀` live inside `∀ N ν`, matching
    the paper's footnote definition of big-O. -/
def claim_2 : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N)
    (ν : Fin N → Measure ℝ) (hprob : ∀ i, IsProbabilityMeasure (ν i)),
    (∀ i, ν i (Set.Icc (0 : ℝ) 1) = 1) →
    (∀ i : Fin N, i ≠ ⟨0, by omega⟩ → armMean (ν i) < armMean (ν ⟨0, by omega⟩)) →
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ,
      ∀ T : ℕ, T₀ ≤ T →
        genRegretExp (by omega) ν hprob T ≤
          C * ((∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
                  1 / (armMean (ν ⟨0, by omega⟩) - armMean (ν a)) ^ 2) ^ 2 *
               Real.log (T : ℝ))

/-- Lemma 1: Expected value of geometric waiting time `X(j, s, y)` equals `1 / F^B_{j+1,y}(s) - 1`
    in `ℝ≥0∞` (exact for all `y ∈ [0, 1]`).
    Note: in Mathlib `ℝ≥0∞` (`ENNReal`), division by zero satisfies 1 / 0 = ⊤
    (by `ENNReal.div_zero one_ne_zero`), NOT 0 (unlike `ℝ`), and ⊤ - 1 = ⊤.
    Hence at `y = 1` and `s ≤ j` (where `binomCDF (j + 1) 1 s = 0`), the RHS equals
    `1 / 0 - 1 = ⊤ - 1 = ⊤`, matching the LHS `geomTrialsExpENN j s 1 = ⊤`; and at
    `y = 0`, `binomCDF (j + 1) 0 s = 1` and both sides equal `0`. -/
def claim_3 : Prop :=
  ∀ (j s : ℕ), s ≤ j → ∀ (y : ℝ), 0 ≤ y → y ≤ 1 →
    geomTrialsExpENN j s y = 1 / ENNReal.ofReal (binomCDF (j + 1) y (s : ℝ)) - 1

/-- Lemma 2: For two-armed Bernoulli Thompson Sampling, `Pr(E_2(t)) >= 1 - 2 / T^2` for all `t`. -/
def aux_stmt_4 : Prop :=
  ∀ (T : ℕ), 1 ≤ T →
  ∀ (μ : Fin 2 → unitInterval), (μ 1 : ℝ) < (μ 0 : ℝ) →
  ∀ (t : Fin T), 1 - 2 / (T : ℝ) ^ 2 ≤ (tsMeasure 2 T T μ).real (tsEventE2 μ t)

/-- Lemma 3: Piecewise upper bound on `E[min{X(j, s(j), y), T}]` over `s(j) ~ Binomial(j, μ₁)`. -/
def aux_stmt_5 : Prop :=
  ∀ (T : ℕ), 1 ≤ T →
  ∀ (μ₁ y : ℝ), 0 < y → y < μ₁ → μ₁ < 1 →
  ∀ (j : ℕ),
    let Δ' := μ₁ - y
    let R := μ₁ * (1 - y) / (y * (1 - μ₁))
    let D := bernoulliKL y μ₁
    ((j : ℝ) < y / D * Real.log R →
      avgGeomTruncExp j μ₁ y T ≤ 1 + 2 / (1 - y) + μ₁ / Δ' * Real.exp (-D * (j : ℝ))) ∧
    (y / D * Real.log R ≤ (j : ℝ) → (j : ℝ) < 4 * Real.log (T : ℝ) / Δ' ^ 2 →
      avgGeomTruncExp j μ₁ y T ≤
        1 + Real.rpow R y / (1 - y) * Real.exp (-D * (j : ℝ)) +
        μ₁ / Δ' * Real.exp (-D * (j : ℝ))) ∧
    (4 * Real.log (T : ℝ) / Δ' ^ 2 ≤ (j : ℝ) →
      avgGeomTruncExp j μ₁ y T ≤ 16 / (T : ℝ))

/-- Lemma 4: For `N`-armed Bernoulli Thompson Sampling, `Pr(E(t)) >= 1 - 4(N-1)/T^2` and
    `Pr(E(t) | s(j) = s) >= 1 - 4(N-1)/T^2` for all `t, j, s <= j` with `Pr(s(j) = s) > 0`. -/
def aux_stmt_6 : Prop :=
  ∀ (N T : ℕ) (hN : 2 ≤ N), 1 ≤ T →
  ∀ (μ : Fin N → unitInterval),
    (∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ)) →
  (∀ t : Fin T,
    1 - 4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2 ≤
      (tsMeasure N T T μ).real (tsEventE (by omega) le_rfl μ t)) ∧
  (∀ (t : Fin T) (j s : ℕ), s ≤ j →
    let M := max T j
    let hM : T ≤ M := le_max_left T j
    let hj : j ≤ M := le_max_right T j
    let P := tsMeasure N T M μ
    let S := tsSuccFirst (by omega) hj
    0 < P.real {ω | S ω = s} →
    1 - 4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2 ≤
      P.real (tsEventE (by omega) hM μ t ∩ {ω | S ω = s}) / P.real {ω | S ω = s})

/-- Lemma 5: Decoupling bound between `γ_j + 1` and `∑_a V_j^{ℓ,a} Δ_a` conditioned on `s(j)`. -/
def aux_stmt_7 : Prop :=
  ∀ (N T : ℕ) (hN : 2 ≤ N), 1 ≤ T →
  ∀ (μ : Fin N → unitInterval),
    (∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ)) →
  ∀ (j : ℕ),
    let P := tsMeasure N T (max T j) μ
    let hM : T ≤ max T j := le_max_left T j
    let hj : j ≤ max T j := le_max_right T j
    let S := tsSuccFirst (by omega) hj
    let P0 := tsMeasure N T T μ
    let lhs := ∫ ω,
      ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
        ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          (tsV (by omega) μ ω j ℓ a : ℝ) * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ∂P0
    let rhs := ∑ s ∈ Finset.range (j + 1),
      P.real {ω | S ω = s} *
        ((if hjT : j < T then
            discCondExp P0 (tsSuccFirst (by omega) (le_of_lt hjT))
              (fun ω => (tsGamma (by omega) μ ω j : ℝ) + 1) s
          else 1) *
         ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
           ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) *
           geomTrialsTruncExp j s ((μ a : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) / 2) T)
    lhs ≤ rhs

/-- Lemma 6: Binomial Chernoff-Hoeffding tail bounds (including the shifted `n+1` bound). -/
def aux_stmt_8 : Prop :=
  ∀ (n : ℕ) (p δ : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ δ →
    binomCDF n p ((n : ℝ) * p - (n : ℝ) * δ) ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2) ∧
    1 - binomCDF n p ((n : ℝ) * p + (n : ℝ) * δ) ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2) ∧
    1 - binomCDF (n + 1) p ((n : ℝ) * p + (n : ℝ) * δ) ≤
      Real.exp (4 * δ) / Real.exp (2 * (n : ℝ) * δ ^ 2)

/-- Fact 1: Beta-Binomial CDF identity `F^{beta}_{α,β}(y) = 1 - F^B_{α+β-1,y}(α-1)`. -/
def aux_stmt_9 : Prop :=
  ∀ (α β : ℕ), 1 ≤ α → 1 ≤ β → ∀ (y : ℝ), 0 ≤ y → y ≤ 1 →
    betaCDF α β y = 1 - binomCDF (α + β - 1) y ((α - 1 : ℕ) : ℝ)

/-- Fact 2: Median of `Binomial(n, p)` is either `⌊np⌋` or `⌈np⌉`. -/
def aux_stmt_10 : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    isBinomMedian n p (Nat.floor ((n : ℝ) * p)) ∨
    isBinomMedian n p (Nat.ceil ((n : ℝ) * p))

/-- Fact 3: Martingale Chernoff-Hoeffding (Azuma-Hoeffding) bounds for `[0,1]`-valued variables. -/
def aux_stmt_11 : Prop :=
  ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (n : ℕ), 1 ≤ n →
    ∀ (μ : ℝ) (X : ℕ → Ω → ℝ),
      (∀ i < n, StronglyMeasurable[ℱ i] (X i)) →
      (∀ i < n, ∀ ω, X i ω ∈ Set.Icc (0 : ℝ) 1) →
      (∫ ω, X 0 ω ∂P) = μ →
      (∀ i, i + 1 < n → P[X (i + 1) | ℱ i] =ᵐ[P] fun _ => μ) →
      ∀ (a : ℝ), 0 ≤ a →
        P.real {ω | (n : ℝ) * μ + a ≤ ∑ i ∈ Finset.range n, X i ω} ≤
          Real.exp (-2 * a ^ 2 / (n : ℝ)) ∧
        P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ (n : ℝ) * μ - a} ≤
          Real.exp (-2 * a ^ 2 / (n : ℝ))

/-- Remark 1: Alternate `N`-armed regret bound
    `E[R(T)] <= O((Δ_max / Δ_min^3) * (∑_{a≥2} 1/Δ_a^2) * ln T)`.
    Per-instance big-O constants `∃ C > 0, ∃ T₀` live inside `∀ N ν`, matching
    the paper's footnote definition of big-O. -/
def claim_4 : Prop :=
  ∀ (N : ℕ) (hN : 2 ≤ N)
    (ν : Fin N → Measure ℝ) (hprob : ∀ i, IsProbabilityMeasure (ν i)),
    (∀ i, ν i (Set.Icc (0 : ℝ) 1) = 1) →
    (∀ i : Fin N, i ≠ ⟨0, by omega⟩ → armMean (ν i) < armMean (ν ⟨0, by omega⟩)) →
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℕ,
      ∀ T : ℕ, T₀ ≤ T →
        let gaps := (Finset.univ.erase (⟨0, by omega⟩ : Fin N)).image
                      (fun a => armMean (ν ⟨0, by omega⟩) - armMean (ν a))
        let hne : gaps.Nonempty :=
          Finset.Nonempty.image ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ _
        genRegretExp (by omega) ν hprob T ≤
          C * (gaps.max' hne / gaps.min' hne ^ 3 *
               (∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
                  1 / (armMean (ν ⟨0, by omega⟩) - armMean (ν a)) ^ 2) *
               Real.log (T : ℝ))

-- =========================================================================
-- Part 3: Helper lemmas for Binomial, Beta, Facts 1-3, Lemma 6
-- =========================================================================

private lemma binomPMF_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    0 ≤ binomPMF n p k := by
  unfold binomPMF
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
    (pow_nonneg (sub_nonneg.mpr hp1) _)

private lemma binomPMF_sum_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), binomPMF n p k = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold binomPMF; ring

private lemma binomPMF_zero_prob (n k : ℕ) :
    binomPMF n 0 k = if k = 0 then 1 else 0 := by
  unfold binomPMF
  cases k with
  | zero => simp
  | succ k => simp [pow_succ]

private lemma binomPMF_one_prob (n k : ℕ) (hk : k ≤ n) :
    binomPMF n 1 k = if k = n then 1 else 0 := by
  unfold binomPMF
  by_cases h : k = n
  · subst h; simp
  · have hlt : n - k ≠ 0 := by omega
    simp [h, zero_pow hlt]

private lemma binomPMF_symm (n : ℕ) (p : ℝ) {k : ℕ} (hk : k ≤ n) :
    binomPMF n (1 - p) (n - k) = binomPMF n p k := by
  unfold binomPMF
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk]
  have h : 1 - (1 - p) = p := by ring
  rw [h]; ring

private lemma binomCDF_eq_sum_nat (n : ℕ) (p x : ℝ) (hx : 0 ≤ x) :
    binomCDF n p x = ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => k ≤ Nat.floor x),
      binomPMF n p k := by
  unfold binomCDF
  congr 1; ext k; simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  exact (Nat.le_floor_iff hx).symm

private lemma binomCDF_eq_sum_range (n : ℕ) (p : ℝ) (s : ℕ) :
    binomCDF n p (s : ℝ) = ∑ k ∈ Finset.range (min s n + 1), binomPMF n p k := by
  rw [binomCDF_eq_sum_nat n p s (Nat.cast_nonneg s), Nat.floor_natCast]
  congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma binomCDF_nonneg (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    0 ≤ binomCDF n p x :=
  Finset.sum_nonneg fun k _ => binomPMF_nonneg n hp0 hp1 k

private lemma binomCDF_le_one (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    binomCDF n p x ≤ 1 := by
  calc binomCDF n p x
      ≤ ∑ k ∈ Finset.range (n + 1), binomPMF n p k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ => binomPMF_nonneg n hp0 hp1 k
    _ = 1 := binomPMF_sum_eq_one n p

private lemma binomCDF_mono_x (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x y : ℝ} (hxy : x ≤ y) :
    binomCDF n p x ≤ binomCDF n p y := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => binomPMF_nonneg n hp0 hp1 k
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, hk.2.trans hxy⟩

private lemma binomCDF_eq_zero_of_neg (n : ℕ) (p : ℝ) {x : ℝ} (hx : x < 0) :
    binomCDF n p x = 0 := by
  unfold binomCDF
  refine Finset.sum_eq_zero fun k hk => ?_
  simp only [Finset.mem_filter] at hk
  linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma binomCDF_eq_one_of_le (n : ℕ) (p : ℝ) {x : ℝ} (hx : (n : ℝ) ≤ x) :
    binomCDF n p x = 1 := by
  have hf : (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ x) = Finset.range (n + 1) := by
    refine Finset.filter_eq_self.mpr fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (Nat.cast_le.mpr hk').trans hx
  rw [binomCDF, hf, binomPMF_sum_eq_one]

private lemma one_sub_binomCDF_nat_eq_tailGe (n : ℕ) (p : ℝ) (s : ℕ) :
    1 - binomCDF n p (s : ℝ) = binomTailGe n p (s + 1) := by
  have hpart :
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => k ≤ s), binomPMF n p k +
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => ¬ k ≤ s), binomPMF n p k =
      ∑ k ∈ Finset.range (n + 1), binomPMF n p k :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have h1 : binomCDF n p (s : ℝ) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => k ≤ s), binomPMF n p k := by
    unfold binomCDF; congr 1; ext k; simp [Nat.cast_le]
  have h2 : binomTailGe n p (s + 1) =
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => ¬ k ≤ s), binomPMF n p k := by
    unfold binomTailGe; congr 1; ext k; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  rw [h1, h2]; linarith [binomPMF_sum_eq_one n p]

private lemma binomCDF_symm_tail (n : ℕ) (p : ℝ) {m : ℕ} (hm : m ≤ n) :
    binomTailGe n p m = binomCDF n (1 - p) ((n - m : ℕ) : ℝ) := by
  unfold binomTailGe binomCDF
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    constructor
    · omega
    · exact Nat.cast_le.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hjn : j ≤ n - m := Nat.cast_le.mp hj.2
    exact ⟨n - j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact (binomPMF_symm n p (by omega)).symm

private lemma binomCDF_succ_eq (n : ℕ) (p : ℝ) (x : ℝ) :
    binomCDF (n + 1) p x = (1 - p) * binomCDF n p x + p * binomCDF n p (x - 1) := by
  by_cases hx : x < 0
  · rw [binomCDF_eq_zero_of_neg _ _ hx, binomCDF_eq_zero_of_neg _ _ hx,
        binomCDF_eq_zero_of_neg _ _ (by linarith)]
    ring
  push_neg at hx
  have h1 : ∀ k : ℕ, binomPMF (n + 1) p (k + 1) =
      p * binomPMF n p k + (1 - p) * binomPMF n p (k + 1) := by
    intro k
    by_cases hkn : k + 1 ≤ n
    · unfold binomPMF
      rw [Nat.choose_succ_succ, Nat.cast_add]
      have hsub1 : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub1, hsub2, pow_succ p k, pow_succ (1 - p) (n - (k + 1))]
      ring
    · by_cases heq : k = n
      · subst heq
        unfold binomPMF
        have hzero : Nat.choose k (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hzero, pow_succ, mul_comm]
      · unfold binomPMF
        have hgt1 : Nat.choose (n + 1) (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hgt2 : Nat.choose n k = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hgt3 : Nat.choose n (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hgt1, hgt2, hgt3]
  set s := Nat.floor x with hs_def
  rw [binomCDF_eq_sum_nat (n + 1) p x hx, binomCDF_eq_sum_nat n p x hx]
  have hs_range : ∀ m : ℕ,
      ∑ k ∈ (Finset.range (m + 1)).filter (fun k : ℕ => k ≤ s), binomPMF m p k =
      ∑ k ∈ Finset.range (s + 1), binomPMF m p k := by
    intro m
    refine Finset.sum_subset_zero_on_sdiff (s₁ := (Finset.range (m + 1)).filter (fun k : ℕ => k ≤ s))
      (s₂ := Finset.range (s + 1)) (fun k hk => ?_) ?_ fun _ _ => rfl
    · simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter] at hk
      have hlt : m < k := by omega
      unfold binomPMF; rw [Nat.choose_eq_zero_of_lt hlt]; simp
  rw [hs_range (n + 1), hs_range n]
  have hprev : binomCDF n p (x - 1) = ∑ k ∈ Finset.range s, binomPMF n p k := by
    by_cases hs0 : s = 0
    · rw [hs0, Finset.range_zero, Finset.sum_empty]
      have hxlt : x < 1 := by
        have := Nat.lt_floor_add_one x
        rw [← hs_def, hs0] at this; simpa using this
      exact binomCDF_eq_zero_of_neg n p (by linarith)
    · have hx1 : 0 ≤ x - 1 := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs0
        linarith [Nat.floor_le hx]
      rw [binomCDF_eq_sum_nat n p (x - 1) hx1]
      have hfl : Nat.floor (x - 1) = s - 1 := by
        have h1' : (s - 1 : ℕ) ≤ x - 1 := by
          have : (s - 1 : ℕ) + 1 = s := by omega
          have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast this
          linarith [Nat.floor_le hx]
        have h2' : x - 1 < ((s - 1 : ℕ) : ℝ) + 1 := by
          have : (s - 1 : ℕ) + 1 = s := by omega
          have hcast : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by exact_mod_cast this
          linarith [Nat.lt_floor_add_one x]
        exact (Nat.floor_eq_iff hx1).mpr ⟨h1', h2'⟩
      rw [hfl]
      have hsub := Finset.sum_subset_zero_on_sdiff (s₁ := (Finset.range (n + 1)).filter (· ≤ s - 1))
        (s₂ := Finset.range s) (f := binomPMF n p)
        (fun k hk => by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
        (fun k hk => by
          simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter] at hk
          have hlt : n < k := by omega
          unfold binomPMF; rw [Nat.choose_eq_zero_of_lt hlt]; simp)
        (fun _ _ => rfl)
      convert hsub
  rw [hprev]
  rw [Finset.sum_range_succ' (binomPMF (n + 1) p) s,
      Finset.sum_range_succ' (binomPMF n p) s]
  have hz : binomPMF (n + 1) p 0 = (1 - p) * binomPMF n p 0 := by
    unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      Nat.sub_zero, one_mul, pow_succ]; ring
  rw [hz]
  have hsum : ∑ k ∈ Finset.range s, binomPMF (n + 1) p (k + 1) =
      p * ∑ k ∈ Finset.range s, binomPMF n p k +
      (1 - p) * ∑ k ∈ Finset.range s, binomPMF n p (k + 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => h1 k
  rw [hsum]; ring

private lemma binomCDF_succ_ge (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    (1 - p) * binomCDF n p x ≤ binomCDF (n + 1) p x := by
  rw [binomCDF_succ_eq]
  have := mul_nonneg hp0 (binomCDF_nonneg n hp0 hp1 (x - 1))
  linarith

private lemma binomCDF_succ_ge_prev (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    binomCDF n p (x - 1) ≤ binomCDF (n + 1) p x := by
  rw [binomCDF_succ_eq]
  have hmono : binomCDF n p (x - 1) ≤ binomCDF n p x := binomCDF_mono_x n hp0 hp1 (by linarith)
  have := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hp1)
  linarith

private lemma binomCDF_succ_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    binomCDF (n + 1) p x ≤ binomCDF n p x := by
  rw [binomCDF_succ_eq]
  have hmono : binomCDF n p (x - 1) ≤ binomCDF n p x := binomCDF_mono_x n hp0 hp1 (by linarith)
  have := mul_le_mul_of_nonneg_left hmono hp0
  linarith

-- Beta integral formula and Fact 1 (aux_stmt_9)

private lemma beta_nat_eq (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    beta (α : ℝ) (β : ℝ) =
      ((Nat.factorial (α - 1) : ℝ) * (Nat.factorial (β - 1) : ℝ)) /
        (Nat.factorial (α + β - 1) : ℝ) := by
  unfold beta
  have h1 : (α : ℝ) = ((α - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show α = (α - 1) + 1 by omega)
  have h2 : (β : ℝ) = ((β - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (show β = (β - 1) + 1 by omega)
  have h3 : (α : ℝ) + (β : ℝ) = ((α + β - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show α + β = (α + β - 1) + 1 by omega)
  rw [h3, h1, h2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial]

-- === MODULE: M01_Part.lean ===
private lemma beta_binom_step (n k : ℕ) (hk : k < n) (y : ℝ) :
    ((Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k - 1) : ℝ))) *
      (∫ x in (0 : ℝ)..y, x ^ k * (1 - x) ^ (n - k - 1)) =
    binomPMF n y (k + 1) +
    if h : k + 1 < n then
      ((Nat.factorial n : ℝ) /
        ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n - (k + 1) - 1) : ℝ))) *
        (∫ x in (0 : ℝ)..y, x ^ (k + 1) * (1 - x) ^ (n - (k + 1) - 1))
    else 0 := by
  have hcont1 : Continuous (fun x : ℝ => x ^ k * (1 - x) ^ (n - k - 1)) := by fun_prop
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun t : ℝ => binomPMF n t (k + 1))
        (((Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k - 1) : ℝ))) *
          (x ^ k * (1 - x) ^ (n - k - 1)) -
         if k + 1 < n then
           ((Nat.factorial n : ℝ) /
             ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n - (k + 1) - 1) : ℝ))) *
             (x ^ (k + 1) * (1 - x) ^ (n - (k + 1) - 1))
         else 0) x := by
    intro x _
    unfold binomPMF
    have hd1 : HasDerivAt (fun t : ℝ => t ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
      simpa using hasDerivAt_pow (k + 1) x
    have hd2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (n - (k + 1)))
        (-((n - (k + 1) : ℕ) : ℝ) * (1 - x) ^ (n - (k + 1) - 1)) x := by
      have hi : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
      have hp := (hasDerivAt_pow (n - (k + 1)) (1 - x)).comp x hi
      exact hp.congr_deriv (by ring)
    have hprod := (hd1.mul hd2).const_mul (Nat.choose n (k + 1) : ℝ)
    have hprod' : HasDerivAt (fun t : ℝ => (Nat.choose n (k + 1) : ℝ) * t ^ (k + 1) * (1 - t) ^ (n - (k + 1)))
        ((Nat.choose n (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * x ^ k * (1 - x) ^ (n - (k + 1)) +
          x ^ (k + 1) * (-((n - (k + 1) : ℕ) : ℝ) * (1 - x) ^ (n - (k + 1) - 1)))) x := by
      simpa only [Pi.mul_apply, mul_assoc] using hprod
    refine hprod'.congr_deriv ?_
    have hchoose : (Nat.choose n (k + 1) : ℝ) =
        (Nat.factorial n : ℝ) /
          ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n - (k + 1)) : ℝ)) := by
      have h := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n by omega)
      have hc : (Nat.choose n (k + 1) : ℝ) * (Nat.factorial (k + 1) : ℝ) *
          (Nat.factorial (n - (k + 1)) : ℝ) = (Nat.factorial n : ℝ) := by exact_mod_cast h
      have hf1 : (Nat.factorial (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : (Nat.factorial (n - (k + 1)) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff (mul_ne_zero hf1 hf2)]; linarith
    have hsub : n - k - 1 = n - (k + 1) := by omega
    rw [hchoose, hsub]
    have hfk : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hfk0 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkp1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfnk0 : (Nat.factorial (n - (k + 1)) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    by_cases hkn : k + 1 < n
    · rw [if_pos hkn]
      have hfnk : (Nat.factorial (n - (k + 1)) : ℝ) =
          ((n - (k + 1) : ℕ) : ℝ) * (Nat.factorial (n - (k + 1) - 1) : ℝ) := by
        have : n - (k + 1) = (n - (k + 1) - 1) + 1 := by omega
        conv_lhs => rw [this]
        rw [Nat.factorial_succ]; push_cast
        have : ((n - (k + 1) - 1 : ℕ) : ℝ) + 1 = ((n - (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast this.symm
        rw [this]
      have hfnk1 : (Nat.factorial (n - (k + 1) - 1) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hnk0 : ((n - (k + 1) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (show n - (k + 1) ≠ 0 by omega)
      rw [hfk, hfnk]
      field_simp [hfk0, hkp1, hfnk1, hnk0]; ring
    · rw [if_neg hkn]
      have heq : n - (k + 1) = 0 := by omega
      rw [heq, hfk]
      simp only [Nat.cast_zero, neg_zero, zero_mul, mul_zero, sub_zero, add_zero]
      field_simp [hfk0, hkp1]
  have hint_fn : Continuous (fun x : ℝ =>
      ((Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k - 1) : ℝ))) *
        (x ^ k * (1 - x) ^ (n - k - 1)) -
      if k + 1 < n then
        ((Nat.factorial n : ℝ) /
          ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n - (k + 1) - 1) : ℝ))) *
          (x ^ (k + 1) * (1 - x) ^ (n - (k + 1) - 1))
      else 0) := by
    by_cases hkn : k + 1 < n <;> simp [hkn] <;> fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_fn.intervalIntegrable 0 y)
  have h0val : binomPMF n 0 (k + 1) = 0 := by simp [binomPMF_zero_prob]
  rw [h0val, sub_zero] at hftc
  have hsplit : (∫ x in (0 : ℝ)..y,
      (((Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k - 1) : ℝ))) *
          (x ^ k * (1 - x) ^ (n - k - 1)) -
       if k + 1 < n then
         ((Nat.factorial n : ℝ) /
           ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n - (k + 1) - 1) : ℝ))) *
           (x ^ (k + 1) * (1 - x) ^ (n - (k + 1) - 1))
       else 0)) =
      ((Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k - 1) : ℝ))) *
        (∫ x in (0 : ℝ)..y, x ^ k * (1 - x) ^ (n - k - 1)) -
      (if k + 1 < n then
        ((Nat.factorial n : ℝ) /
          ((Nat.factorial (k + 1) : ℝ) * (Nat.factorial (n - (k + 1) - 1) : ℝ))) *
          (∫ x in (0 : ℝ)..y, x ^ (k + 1) * (1 - x) ^ (n - (k + 1) - 1))
       else 0) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 y)
          (Continuous.intervalIntegrable (by by_cases h : k + 1 < n <;> simp [h] <;> fun_prop) 0 y)]
    congr 1
    · exact intervalIntegral.integral_const_mul _ _
    · by_cases h : k + 1 < n
      · simp only [if_pos h]; exact intervalIntegral.integral_const_mul _ _
      · simp [if_neg h]
  rw [hsplit] at hftc
  by_cases h : k + 1 < n
  · simp only [dif_pos h, if_pos h] at hftc ⊢; linarith
  · simp only [dif_neg h, if_neg h] at hftc ⊢; linarith

private lemma beta_binom_integral_eq (n : ℕ) (k : ℕ) (hk : k < n) (y : ℝ) :
    ((Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k - 1) : ℝ))) *
      (∫ x in (0 : ℝ)..y, x ^ k * (1 - x) ^ (n - k - 1)) =
    binomTailGe n y (k + 1) := by
  induction d : n - k - 1 generalizing k with
  | zero =>
    have hstep := beta_binom_step n k hk y
    have hnot : ¬ k + 1 < n := by omega
    simp only [dif_neg hnot, add_zero] at hstep
    simp only [d] at hstep
    rw [hstep]
    unfold binomTailGe
    have hf : (Finset.range (n + 1)).filter (fun j : ℕ => k + 1 ≤ j) = {n} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hf, Finset.sum_singleton]
    congr 1; omega
  | succ m ih =>
    have hkn : k + 1 < n := by omega
    have hstep := beta_binom_step n k hk y
    simp only [dif_pos hkn] at hstep
    simp only [d] at hstep
    rw [hstep]
    have hih := ih (k + 1) hkn (by omega)
    rw [show n - (k + 1) - 1 = m by omega, hih]
    unfold binomTailGe
    have hf : (Finset.range (n + 1)).filter (fun j : ℕ => k + 1 ≤ j) =
        insert (k + 1) ((Finset.range (n + 1)).filter (fun j : ℕ => k + 2 ≤ j)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]; omega
    rw [hf, Finset.sum_insert]
    simp

private lemma betaCDF_eq_intervalIntegral_clean (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    betaCDF α β y =
      (1 / beta (α : ℝ) (β : ℝ)) *
        ∫ x in (0 : ℝ)..y, x ^ (α - 1) * (1 - x) ^ (β - 1) := by
  have hαpos : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hβpos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  have hbpos : 0 < beta (α : ℝ) (β : ℝ) := beta_pos hαpos hβpos
  have hmeas : betaCDF α β y =
      (∫⁻ x in Set.Iic y, betaPDF (α : ℝ) (β : ℝ) x ∂volume).toReal := by
    unfold betaCDF betaMeasure
    rw [Measure.real, withDensity_apply _ measurableSet_Iic]
  rw [hmeas]
  have hset : ∫⁻ x in Set.Iic y, betaPDF (α : ℝ) (β : ℝ) x ∂volume =
      ∫⁻ x in Set.Ioc (0 : ℝ) y,
        ENNReal.ofReal ((1 / beta (α : ℝ) (β : ℝ)) * x ^ (α - 1) * (1 - x) ^ (β - 1)) ∂volume := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_
    have h1 : ({1} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact Real.volume_singleton
    filter_upwards [h1] with x hx1
    simp only [Set.indicator]
    by_cases hxy : x ∈ Set.Iic y
    · by_cases hxpos : 0 < x
      · have hxoc : x ∈ Set.Ioc (0 : ℝ) y := ⟨hxpos, hxy⟩
        have hxlt : x < 1 := lt_of_le_of_ne (le_trans hxy hy1) (by simpa using hx1)
        rw [if_pos hxy, if_pos hxoc, betaPDF_eq, if_pos ⟨hxpos, hxlt⟩]
        have hsub1 : (α : ℝ) - 1 = ((α - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (α : ℤ) - 1 = (α - 1 : ℕ) by omega)
        have hsub2 : (β : ℝ) - 1 = ((β - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (β : ℤ) - 1 = (β - 1 : ℕ) by omega)
        rw [hsub1, hsub2, Real.rpow_natCast, Real.rpow_natCast]
      · have hnotoc : x ∉ Set.Ioc (0 : ℝ) y := fun h => hxpos h.1
        rw [if_pos hxy, if_neg hnotoc, betaPDF_eq_zero_of_nonpos (not_lt.mp hxpos)]
    · have hnotoc : x ∉ Set.Ioc (0 : ℝ) y := fun h => hxy h.2
      rw [if_neg hxy, if_neg hnotoc]
  rw [hset]
  have hnn : ∀ x ∈ Set.Ioc (0 : ℝ) y,
      0 ≤ (1 / beta (α : ℝ) (β : ℝ)) * x ^ (α - 1) * (1 - x) ^ (β - 1) := by
    intro x hx
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt hx.1) _))
      (pow_nonneg (by linarith [hx.2, hy1]) _)
  have hcont : Continuous (fun x : ℝ =>
      (1 / beta (α : ℝ) (β : ℝ)) * x ^ (α - 1) * (1 - x) ^ (β - 1)) := by fun_prop
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (hcont.integrableOn_Ioc) ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hnn))]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc hnn)]
  rw [← intervalIntegral.integral_of_le hy0]
  rw [show (fun x : ℝ => (1 / beta (α : ℝ) (β : ℝ)) * x ^ (α - 1) * (1 - x) ^ (β - 1)) =
      (fun x : ℝ => (1 / beta (α : ℝ) (β : ℝ)) * (x ^ (α - 1) * (1 - x) ^ (β - 1))) by
        ext x; ring]
  exact intervalIntegral.integral_const_mul _ _

/-- Proof of Fact 1 (Beta-Binomial CDF identity). -/
theorem aux_proof_9 : aux_stmt_9 := by
  intro α β hα hβ y hy0 hy1
  rw [betaCDF_eq_intervalIntegral_clean α β hα hβ hy0 hy1]
  rw [beta_nat_eq α β hα hβ]
  set n := α + β - 1
  set k := α - 1
  have hkn : k < n := by omega
  have hsub : n - k - 1 = β - 1 := by omega
  have hfac : 1 / ((Nat.factorial (α - 1) : ℝ) * (Nat.factorial (β - 1) : ℝ) /
      (Nat.factorial (α + β - 1) : ℝ)) =
      (Nat.factorial n : ℝ) / ((Nat.factorial k : ℝ) * (Nat.factorial (n - k - 1) : ℝ)) := by
    rw [one_div_div, hsub]
  rw [hfac, ← hsub, beta_binom_integral_eq n k hkn y]
  exact (one_sub_binomCDF_nat_eq_tailGe n y k).symm

-- Helper: Beta CDF monotonicity and bounds
private lemma betaCDF_nonneg (α β : ℕ) (y : ℝ) : 0 ≤ betaCDF α β y :=
  measureReal_nonneg

private lemma betaCDF_le_one (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (y : ℝ) :
    betaCDF α β y ≤ 1 := by
  haveI : IsProbabilityMeasure (betaMeasure (α : ℝ) (β : ℝ)) :=
    isProbabilityMeasureBeta (by exact_mod_cast hα) (by exact_mod_cast hβ)
  exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

private lemma betaCDF_mono (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {x y : ℝ} (hxy : x ≤ y) : betaCDF α β x ≤ betaCDF α β y := by
  haveI : IsProbabilityMeasure (betaMeasure (α : ℝ) (β : ℝ)) :=
    isProbabilityMeasureBeta (by exact_mod_cast hα) (by exact_mod_cast hβ)
  exact measureReal_mono (Set.Iic_subset_Iic.mpr hxy)

private lemma betaCDF_zero_of_le (α β : ℕ) {y : ℝ} (hy : y ≤ 0) : betaCDF α β y = 0 := by
  unfold betaCDF betaMeasure
  rw [Measure.real, withDensity_apply _ measurableSet_Iic]
  have h : ∫⁻ x in Set.Iic y, betaPDF (α : ℝ) (β : ℝ) x ∂volume = 0 := by
    refine setLIntegral_eq_zero measurableSet_Iic fun x hx => ?_
    exact betaPDF_eq_zero_of_nonpos (hx.trans hy)
  simp [h]

private lemma betaCDF_one_of_ge (α β : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {y : ℝ} (hy : 1 ≤ y) : betaCDF α β y = 1 := by
  haveI : IsProbabilityMeasure (betaMeasure (α : ℝ) (β : ℝ)) :=
    isProbabilityMeasureBeta (by exact_mod_cast hα) (by exact_mod_cast hβ)
  have h0 : (betaMeasure (α : ℝ) (β : ℝ)) (Set.Iic y)ᶜ = 0 := by
    rw [betaMeasure, withDensity_apply _ measurableSet_Iic.compl]
    refine setLIntegral_eq_zero measurableSet_Iic.compl fun x hx => ?_
    exact betaPDF_eq_zero_of_one_le (le_trans hy (le_of_not_ge hx))
  have hc := measure_add_measure_compl (μ := betaMeasure (α : ℝ) (β : ℝ)) (s := Set.Iic y) measurableSet_Iic
  rw [h0, add_zero, measure_univ] at hc
  simp [betaCDF, Measure.real, hc]

private lemma binomCDF_anti_p (n : ℕ) (x : ℝ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    binomCDF n q x ≤ binomCDF n p x := by
  by_cases hx : x < 0
  · rw [binomCDF_eq_zero_of_neg _ _ hx, binomCDF_eq_zero_of_neg _ _ hx]
  push_neg at hx
  set k := Nat.floor x
  by_cases hkn : n ≤ k
  · rw [binomCDF_eq_one_of_le n q (le_trans (Nat.cast_le.mpr hkn) (Nat.floor_le hx)),
        binomCDF_eq_one_of_le n p (le_trans (Nat.cast_le.mpr hkn) (Nat.floor_le hx))]
  · have hlt : k < n := not_le.mp hkn
    have hα : 1 ≤ k + 1 := by omega
    have hβ : 1 ≤ n - k := by omega
    have heq_p := aux_proof_9 (k + 1) (n - k) hα hβ p hp0 (hpq.trans hq1)
    have heq_q := aux_proof_9 (k + 1) (n - k) hα hβ q (hp0.trans hpq) hq1
    have hlen : k + 1 + (n - k) - 1 = n := by omega
    rw [hlen] at heq_p heq_q
    rw [binomCDF_eq_sum_nat n p x hx, binomCDF_eq_sum_nat n q x hx]
    have hfc : ∀ r : ℝ,
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j : ℕ => j ≤ k), binomPMF n r j =
        binomCDF n r (k : ℝ) := by
      intro r; unfold binomCDF; congr 1; ext j; simp [Nat.cast_le]
    rw [hfc p, hfc q]
    have hbm := betaCDF_mono (k + 1) (n - k) hα hβ hpq
    simp only [Nat.add_sub_cancel] at heq_p heq_q
    linarith

private lemma binomTailGe_mono_p (n m : ℕ) {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    binomTailGe n p m ≤ binomTailGe n q m := by
  by_cases hm : m ≤ n
  · rw [binomCDF_symm_tail n p hm, binomCDF_symm_tail n q hm]
    exact binomCDF_anti_p n _ (sub_nonneg.mpr hq1) (by linarith) (sub_le_self 1 hp0)
  · have hzero : ∀ r : ℝ, binomTailGe n r m = 0 := fun r => by
      unfold binomTailGe
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hk; omega
    rw [hzero p, hzero q]

-- Fact 2 (aux_stmt_10): Binomial median is floor(np) or ceil(np)
private lemma log_ratio_gt_helper {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 ≤ 2 * t / (1 - t ^ 2) - (Real.log (1 + t) - Real.log (1 - t)) := by
  have hd : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => 2 * u / (1 - u ^ 2) - (Real.log (1 + u) - Real.log (1 - u)))
        (4 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 ht1
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith
    have h1sq : 0 < 1 - x ^ 2 := by nlinarith
    have hda : HasDerivAt (fun u : ℝ => 2 * u) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have hdb : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * x) x := by
      simpa [mul_comm] using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    have hd1 := hda.div hdb (ne_of_gt h1sq)
    have hd2 := ((hasDerivAt_id x).const_add (1 : ℝ)).log (ne_of_gt h1p)
    have hd3 := ((hasDerivAt_id x).const_sub (1 : ℝ)).log (ne_of_gt h1m)
    exact (hd1.sub (hd2.sub hd3)).congr_deriv (by
      dsimp only [id, Pi.sub_apply]
      have hne1 : 1 - x ≠ 0 := ne_of_gt h1m
      have hne2 : 1 + x ≠ 0 := ne_of_gt h1p
      have hne3 : 1 - x ^ 2 ≠ 0 := ne_of_gt h1sq
      field_simp [hne1, hne2, hne3]; ring)
  have hmono : MonotoneOn
      (fun u : ℝ => 2 * u / (1 - u ^ 2) - (Real.log (1 + u) - Real.log (1 - u)))
      (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      positivity
  have h0 := hmono (Set.left_mem_Icc.mpr (le_of_lt ht0))
    (Set.right_mem_Icc.mpr (le_of_lt ht0)) (le_of_lt ht0)
  simpa using h0

private lemma artanh_div_mono {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) :
    (Real.log (1 + u) - Real.log (1 - u)) / u ≤
    (Real.log (1 + v) - Real.log (1 - v)) / v := by
  have hd : ∀ x ∈ Set.Icc u v,
      HasDerivAt (fun t : ℝ => (Real.log (1 + t) - Real.log (1 - t)) / t)
        ((2 * x / (1 - x ^ 2) - (Real.log (1 + x) - Real.log (1 - x))) / x ^ 2) x := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hu0 hx.1
    have hx1 : x < 1 := lt_of_le_of_lt hx.2 hv1
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have h1sq : 0 < 1 - x ^ 2 := by nlinarith
    have hd2 := ((hasDerivAt_id x).const_add (1 : ℝ)).log (ne_of_gt h1p)
    have hd3 := ((hasDerivAt_id x).const_sub (1 : ℝ)).log (ne_of_gt h1m)
    have hdq := (hd2.sub hd3).div (hasDerivAt_id x) (ne_of_gt hx0)
    exact hdq.congr_deriv (by
      dsimp only [id, Pi.sub_apply]
      have hne0 : x ≠ 0 := ne_of_gt hx0
      have hne1 : 1 - x ≠ 0 := ne_of_gt h1m
      have hne2 : 1 + x ≠ 0 := ne_of_gt h1p
      have hne3 : 1 - x ^ 2 ≠ 0 := ne_of_gt h1sq
      field_simp [hne0, hne1, hne2, hne3]; ring)
  have hmono : MonotoneOn (fun t : ℝ => (Real.log (1 + t) - Real.log (1 - t)) / t) (Set.Icc u v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v) ?_ ?_ ?_
    · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hd x hxm).deriv]
      exact div_nonneg (log_ratio_gt_helper (lt_of_lt_of_le hu0 hxm.1) (lt_of_le_of_lt hxm.2 hv1))
        (sq_nonneg x)
  exact hmono (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv

private lemma binomTailGe_at_mean_ge_half_left (n k : ℕ) (hk1 : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (1 : ℝ) / 2 ≤ binomTailGe n ((k : ℝ) / (n : ℝ)) k := by
  set p := (k : ℝ) / (n : ℝ)
  set m := n - k
  have hkm : k ≤ m := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hp0 : 0 < p := div_pos hkpos hnpos
  have hp1 : p < 1 := by
    rw [div_lt_one hnpos]; exact_mod_cast (show k < n by omega)
  have h1p : 1 - p = (m : ℝ) / (n : ℝ) := by
    show 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ)
    rw [Nat.cast_sub (by omega)]; have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnpos; field_simp [hn0]
  have hratio : ∀ j : ℕ, 1 ≤ j → j ≤ n →
      binomPMF n p j = binomPMF n p (j - 1) * (((n - j + 1 : ℕ) : ℝ) * (k : ℝ) / ((j : ℝ) * (m : ℝ))) := by
    intro j hj1 hjn
    unfold binomPMF
    have hchoose : (Nat.choose n j : ℝ) * (j : ℝ) = (Nat.choose n (j - 1) : ℝ) * ((n - j + 1 : ℕ) : ℝ) := by
      have := Nat.choose_succ_right_eq n (j - 1)
      have hj' : j - 1 + 1 = j := by omega
      have hsub : n - (j - 1) = n - j + 1 := by omega
      rw [hj', hsub] at this
      exact_mod_cast this
    have hpj : p ^ j = p ^ (j - 1) * p := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
    have hqj : (1 - p) ^ (n - (j - 1)) = (1 - p) ^ (n - j) * (1 - p) := by
      conv_lhs => rw [show n - (j - 1) = (n - j) + 1 by omega, pow_succ]
    rw [hpj, hqj]
    have hpq : p / (1 - p) = (k : ℝ) / (m : ℝ) := by
      rw [h1p]; show (k : ℝ) / (n : ℝ) / ((m : ℝ) / (n : ℝ)) = _; field_simp
    have h1ppos : 0 < 1 - p := sub_pos.mpr hp1
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hc' : (Nat.choose n j : ℝ) =
        (Nat.choose n (j - 1) : ℝ) * ((n - j + 1 : ℕ) : ℝ) / (j : ℝ) := by
      rw [eq_div_iff (ne_of_gt hjpos)]; exact hchoose
    rw [hc']
    have hpm : p = (k : ℝ) / (m : ℝ) * (1 - p) := by
      rw [← hpq]; field_simp
    have hpm_lhs : p ^ (j - 1) * p = p ^ (j - 1) * ((k : ℝ) / (m : ℝ) * (1 - p)) :=
      congrArg _ hpm
    rw [hpm_lhs]; have hne1 : 1 - p ≠ 0 := ne_of_gt h1ppos; have hne2 : (m : ℝ) ≠ 0 := ne_of_gt hmpos
    have hne3 : (j : ℝ) ≠ 0 := ne_of_gt hjpos; field_simp [hne1, hne2, hne3]
  have hpair : ∀ r : ℕ, r < k → binomPMF n p (k - 1 - r) ≤ binomPMF n p (k + r) := by
    intro r
    induction r with
    | zero =>
      intro _
      have h := hratio k hk1 (by omega)
      simp only [Nat.add_zero] at h ⊢
      rw [h]
      have hge1 : (1 : ℝ) ≤ ((n - k + 1 : ℕ) : ℝ) * (k : ℝ) / ((k : ℝ) * (m : ℝ)) := by
        rw [one_le_div (mul_pos hkpos hmpos)]
        have : m ≤ n - k + 1 := by omega
        exact_mod_cast (show k * m ≤ (n - k + 1) * k by nlinarith)
      exact le_mul_of_one_le_right (binomPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) (k - 1)) hge1
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have h1 := hratio (k + r + 1) (by omega) (by omega)
      have h2 := hratio (k - 1 - r) (by omega) (by omega)
      have h1s : k + r + 1 - 1 = k + r := by omega
      have h2s : k - 1 - r - 1 = k - 1 - (r + 1) := by omega
      have h1n : n - (k + r + 1) + 1 = m - r := by omega
      have h2n : n - (k - 1 - r) + 1 = m + r + 2 := by omega
      rw [h1s, h1n] at h1
      rw [h2s, h2n] at h2
      have hf1 : (0 : ℝ) < (((m - r : ℕ) : ℝ) * (k : ℝ)) / (((k + r + 1 : ℕ) : ℝ) * (m : ℝ)) := by
        have : (0 : ℝ) < ((m - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - r by omega)
        positivity
      have hf2 : (0 : ℝ) < (((m + r + 2 : ℕ) : ℝ) * (k : ℝ)) / (((k - 1 - r : ℕ) : ℝ) * (m : ℝ)) := by
        have : (0 : ℝ) < ((k - 1 - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 - r by omega)
        positivity
      have hprod_ge : (1 : ℝ) ≤
          ((((m - r : ℕ) : ℝ) * (k : ℝ)) / (((k + r + 1 : ℕ) : ℝ) * (m : ℝ))) *
          ((((m + r + 2 : ℕ) : ℝ) * (k : ℝ)) / (((k - 1 - r : ℕ) : ℝ) * (m : ℝ))) := by
        have hd1 : (0 : ℝ) < ((k + r + 1 : ℕ) : ℝ) * (m : ℝ) := by
          have : (0 : ℝ) < ((k + r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + r + 1 by omega)
          positivity
        have hd2 : (0 : ℝ) < ((k - 1 - r : ℕ) : ℝ) * (m : ℝ) := by
          have : (0 : ℝ) < ((k - 1 - r : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - 1 - r by omega)
          positivity
        rw [div_mul_div_comm, one_le_div (mul_pos hd1 hd2)]
        have hmr : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
        have hkr : ((k - 1 - r : ℕ) : ℝ) = (k : ℝ) - 1 - (r : ℝ) := by
          have : (k - 1 - r : ℕ) + (r + 1) = k := by omega
          have hc : ((k - 1 - r : ℕ) : ℝ) + ((r : ℝ) + 1) = (k : ℝ) := by exact_mod_cast this
          linarith
        rw [hmr, hkr]; push_cast
        have hkmr : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
        have hrr : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (show r + 1 ≤ k by omega)
        nlinarith [sq_nonneg ((r : ℝ) + 1), mul_nonneg (sub_nonneg.mpr hkmr) (by positivity : (0 : ℝ) ≤ (m : ℝ) + (k : ℝ)),
                   show ((m : ℝ) - (r : ℝ)) * ((m : ℝ) + (r : ℝ) + 2) = ((m : ℝ) + 1) ^ 2 - ((r : ℝ) + 1) ^ 2 by ring,
                   show ((k : ℝ) + (r : ℝ) + 1) * ((k : ℝ) - 1 - (r : ℝ)) = (k : ℝ) ^ 2 - ((r : ℝ) + 1) ^ 2 by ring]
      have hnn := binomPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) (k - 1 - (r + 1))
      calc binomPMF n p (k - 1 - (r + 1))
          ≤ binomPMF n p (k - 1 - (r + 1)) *
            (((((m - r : ℕ) : ℝ) * (k : ℝ)) / (((k + r + 1 : ℕ) : ℝ) * (m : ℝ))) *
             ((((m + r + 2 : ℕ) : ℝ) * (k : ℝ)) / (((k - 1 - r : ℕ) : ℝ) * (m : ℝ)))) :=
            le_mul_of_one_le_right hnn hprod_ge
        _ = (binomPMF n p (k - 1 - (r + 1)) *
              ((((m + r + 2 : ℕ) : ℝ) * (k : ℝ)) / (((k - 1 - r : ℕ) : ℝ) * (m : ℝ)))) *
            ((((m - r : ℕ) : ℝ) * (k : ℝ)) / (((k + r + 1 : ℕ) : ℝ) * (m : ℝ))) := by ring
        _ = binomPMF n p (k - 1 - r) *
            ((((m - r : ℕ) : ℝ) * (k : ℝ)) / (((k + r + 1 : ℕ) : ℝ) * (m : ℝ))) := by rw [← h2]
        _ ≤ binomPMF n p (k + r) *
            ((((m - r : ℕ) : ℝ) * (k : ℝ)) / (((k + r + 1 : ℕ) : ℝ) * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right ih' (le_of_lt hf1)
        _ = binomPMF n p (k + (r + 1)) := by
            rw [← Nat.add_assoc]; exact h1.symm
  have hlow_le_high : binomCDF n p ((k - 1 : ℕ) : ℝ) ≤ binomTailGe n p k := by
    have hlow : binomCDF n p ((k - 1 : ℕ) : ℝ) =
        ∑ r ∈ Finset.range k, binomPMF n p (k - 1 - r) := by
      rw [binomCDF_eq_sum_range, show min (k - 1) n + 1 = k by omega]
      refine Finset.sum_bij (fun j _ => k - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_range] at hj₁ hj₂; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨k - 1 - r, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj; simp only [Finset.mem_range] at hj; congr 1; omega
    have hsub : ∑ r ∈ Finset.range k, binomPMF n p (k + r) ≤ binomTailGe n p k := by
      unfold binomTailGe
      have hinj : ∑ r ∈ Finset.range k, binomPMF n p (k + r) =
          ∑ j ∈ (Finset.range k).image (k + ·), binomPMF n p j := by
        rw [Finset.sum_image]; intro a _ b _ h; exact Nat.add_left_cancel h
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun j _ _ => binomPMF_nonneg n (le_of_lt hp0) (le_of_lt hp1) j
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega
    rw [hlow]
    exact (Finset.sum_le_sum fun r hr => hpair r (Finset.mem_range.mp hr)).trans hsub
  have hsum := one_sub_binomCDF_nat_eq_tailGe n p (k - 1)
  rw [show k - 1 + 1 = k by omega] at hsum
  linarith

private lemma binomTailGe_at_mean_ge_half_right (n k : ℕ) (hk : 2 * k > n) (hkn : k ≤ n) :
    (1 : ℝ) / 2 ≤ binomTailGe n ((k : ℝ) / (n : ℝ)) k := by
  by_cases heq : k = n
  · rcases heq with rfl
    have hnpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    rw [div_self (ne_of_gt hnpos)]
    unfold binomTailGe
    have hf : (Finset.range (k + 1)).filter (fun j : ℕ => k ≤ j) = {k} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
    rw [hf, Finset.sum_singleton, binomPMF_one_prob k k le_rfl]; norm_num
  have hlt : k < n := lt_of_le_of_ne hkn heq
  set a := k
  set b := n - k + 1
  have ha : 2 ≤ a := by omega
  have hb : 2 ≤ b := by omega
  have hab : b ≤ a := by omega
  set M : ℝ := ((a - 1 : ℕ) : ℝ) / ((a + b - 2 : ℕ) : ℝ)
  have hden_pos : (0 : ℝ) < ((a + b - 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ a + b - 2 by omega)
  have hM_half : (1 : ℝ) / 2 ≤ M := by
    show (1 : ℝ) / 2 ≤ ((a - 1 : ℕ) : ℝ) / ((a + b - 2 : ℕ) : ℝ)
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have : a + b - 2 ≤ 2 * (a - 1) := by omega
    have hcast : ((a + b - 2 : ℕ) : ℝ) ≤ 2 * ((a - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hM_lt1 : M < 1 := by
    show ((a - 1 : ℕ) : ℝ) / ((a + b - 2 : ℕ) : ℝ) < 1
    rw [div_lt_one hden_pos]; exact_mod_cast (show a - 1 < a + b - 2 by omega)
  have hM_le_p : M ≤ (k : ℝ) / (n : ℝ) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    show ((a - 1 : ℕ) : ℝ) / ((a + b - 2 : ℕ) : ℝ) ≤ (k : ℝ) / (n : ℝ)
    rw [div_le_div_iff₀ hden_pos hnpos]
    have h1 : a - 1 = k - 1 := rfl
    have h2 : a + b - 2 = n - 1 := by omega
    rw [h1, h2]
    have hnat : (k - 1) * n ≤ k * (n - 1) := by
      have hk' : (k - 1) + 1 = k := by omega
      have hn' : (n - 1) + 1 = n := by omega
      nlinarith
    exact_mod_cast hnat
  have hp0 : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  have hp1 : (k : ℝ) / (n : ℝ) ≤ 1 := by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    exact (div_le_one hnpos).mpr (Nat.cast_le.mpr hkn)
  have hmono_tail := binomTailGe_mono_p n k (by linarith) hM_le_p hp1
  have hbetaM : betaCDF a b M = binomTailGe n M k := by
    have h := aux_proof_9 a b (by omega) (by omega) M (by linarith) (le_of_lt hM_lt1)
    have hlen : a + b - 1 = n := by omega
    rw [hlen] at h
    have htail := one_sub_binomCDF_nat_eq_tailGe n M (a - 1)
    rw [show a - 1 + 1 = k by omega] at htail
    linarith
  -- Show betaCDF a b M >= 1/2 by comparing f(M - s) >= f(M + s) for s in (0, 1 - M)
  set f : ℝ → ℝ := fun x => x ^ (a - 1) * (1 - x) ^ (b - 1)
  have hf_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := fun x hx =>
    mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _)
  have hf_comp : ∀ s ∈ Set.Ioo (0 : ℝ) (1 - M), f (M + s) ≤ f (M - s) := by
    intro s hs
    have h1M : 0 < 1 - M := sub_pos.mpr hM_lt1
    have hMpos : 0 < M := by linarith
    have hMs_pos : 0 < M - s := by linarith [hs.2, hM_half]
    have h1Ms_pos : 0 < 1 - M - s := by linarith [hs.2]
    have hMp_pos : 0 < M + s := by linarith [hs.1]
    have h1Mp_pos : 0 < 1 - M + s := by linarith [hs.1]
    have hpos_l : 0 < f (M + s) := mul_pos (pow_pos hMp_pos _) (pow_pos (by linarith : 0 < 1 - (M + s)) _)
    have hpos_r : 0 < f (M - s) := mul_pos (pow_pos hMs_pos _) (pow_pos (by linarith : 0 < 1 - (M - s)) _)
    rw [← Real.log_le_log_iff hpos_l hpos_r]
    set u := s / M
    set v := s / (1 - M)
    have hu0 : 0 < u := div_pos hs.1 hMpos
    have huv : u ≤ v := div_le_div_of_nonneg_left (le_of_lt hs.1) h1M (by linarith)
    have hv1 : v < 1 := (div_lt_one h1M).mpr hs.2
    have hguv := artanh_div_mono hu0 huv hv1
    set c : ℝ := ((a + b - 2 : ℕ) : ℝ)
    have hc_pos : 0 < c := hden_pos
    have ha1 : ((a - 1 : ℕ) : ℝ) = c * M := by
      dsimp only [c, M]; rw [mul_div_cancel₀ _ (ne_of_gt hden_pos)]
    have hb1 : ((b - 1 : ℕ) : ℝ) = c * (1 - M) := by
      have : ((a - 1 : ℕ) : ℝ) + ((b - 1 : ℕ) : ℝ) = c := by
        dsimp only [c]; exact_mod_cast (show (a - 1) + (b - 1) = a + b - 2 by omega)
      linarith
    have hlog_eq : Real.log (f (M - s)) - Real.log (f (M + s)) =
        c * s * ((Real.log (1 + v) - Real.log (1 - v)) / v -
                 (Real.log (1 + u) - Real.log (1 - u)) / u) := by
      dsimp only [f]
      rw [show 1 - (M - s) = 1 - M + s by ring, show 1 - (M + s) = 1 - M - s by ring,
          Real.log_mul (ne_of_gt (pow_pos hMs_pos _)) (ne_of_gt (pow_pos h1Mp_pos _)),
          Real.log_mul (ne_of_gt (pow_pos hMp_pos _)) (ne_of_gt (pow_pos h1Ms_pos _)),
          Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, ha1, hb1]
      have hsub1 : M - s = M * (1 - u) := by dsimp [u]; field_simp [ne_of_gt hMpos]
      have hsub2 : M + s = M * (1 + u) := by dsimp [u]; field_simp [ne_of_gt hMpos]
      have hsub3 : 1 - M + s = (1 - M) * (1 + v) := by dsimp [v]; field_simp [ne_of_gt h1M]
      have hsub4 : 1 - M - s = (1 - M) * (1 - v) := by dsimp [v]; field_simp [ne_of_gt h1M]
      rw [hsub1, hsub2, hsub3, hsub4,
          Real.log_mul (ne_of_gt hMpos) (by linarith [show u < 1 by linarith]),
          Real.log_mul (ne_of_gt hMpos) (by linarith),
          Real.log_mul (ne_of_gt h1M) (by linarith),
          Real.log_mul (ne_of_gt h1M) (by linarith)]
      have hsu : s / u = M := by dsimp [u]; field_simp [ne_of_gt hs.1, ne_of_gt hMpos]
      have hsv : s / v = 1 - M := by dsimp [v]; field_simp [ne_of_gt hs.1, ne_of_gt h1M]
      have hcalc : c * s * ((Real.log (1 + v) - Real.log (1 - v)) / v -
                   (Real.log (1 + u) - Real.log (1 - u)) / u) =
          c * (s / v) * (Real.log (1 + v) - Real.log (1 - v)) -
          c * (s / u) * (Real.log (1 + u) - Real.log (1 - u)) := by ring
      rw [hcalc, hsu, hsv]; ring
    linarith [mul_nonneg (mul_nonneg (le_of_lt hc_pos) (le_of_lt hs.1)) (sub_nonneg.mpr hguv)]
  have hint_comp : (∫ x in M..(1 : ℝ), f x) ≤ ∫ x in (0 : ℝ)..M, f x := by
    have hcont : Continuous f := by fun_prop
    have hi1 : (∫ x in M..(1 : ℝ), f x) = ∫ s in (0 : ℝ)..(1 - M), f (M + s) := by
      simpa using (intervalIntegral.integral_comp_add_left f M (a := (0 : ℝ)) (b := 1 - M)).symm
    have hi2 : (∫ s in (0 : ℝ)..(1 - M), f (M - s)) = ∫ x in (2 * M - 1)..M, f x := by
      simpa [show M - (1 - M) = 2 * M - 1 by ring] using
        intervalIntegral.integral_comp_sub_left f M (a := (0 : ℝ)) (b := 1 - M)
    have hle1 : (∫ s in (0 : ℝ)..(1 - M), f (M + s)) ≤ ∫ s in (0 : ℝ)..(1 - M), f (M - s) := by
      rw [intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_mono_on (Continuous.integrableOn_Ioc (by fun_prop))
        (Continuous.integrableOn_Ioc (by fun_prop)) measurableSet_Ioc ?_
      intro s hs
      by_cases h1 : s = 1 - M
      · subst h1
        have hM1 : M + (1 - M) = 1 := by ring
        rw [hM1]; dsimp [f]
        rw [sub_self, zero_pow (show b - 1 ≠ 0 by omega), mul_zero]
        exact hf_nn _ ⟨by linarith, by linarith⟩
      · exact hf_comp s ⟨hs.1, lt_of_le_of_ne hs.2 h1⟩
    have hcont : Continuous f := by fun_prop
    have hle2 : (∫ x in (2 * M - 1)..M, f x) ≤ ∫ x in (0 : ℝ)..M, f x := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (0 : ℝ) (2 * M - 1))
        (hcont.intervalIntegrable (μ := volume) (2 * M - 1) M)
      have hnn : 0 ≤ ∫ x in (0 : ℝ)..(2 * M - 1), f x :=
        intervalIntegral.integral_nonneg (by linarith) fun x hx => hf_nn x ⟨hx.1, by linarith [hx.2]⟩
      linarith
    linarith
  have htot := betaCDF_eq_intervalIntegral_clean a b (by omega) (by omega) (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  rw [betaCDF_one_of_ge a b (by omega) (by omega) le_rfl] at htot
  have hMval := betaCDF_eq_intervalIntegral_clean a b (by omega) (by omega) (by linarith) (le_of_lt hM_lt1)
  have hcont : Continuous f := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (0 : ℝ) M)
    (hcont.intervalIntegrable (μ := volume) M (1 : ℝ))
  have hbpos : 0 < beta (a : ℝ) (b : ℝ) := beta_pos (by exact_mod_cast (show 1 ≤ a by omega))
    (by exact_mod_cast (show 1 ≤ b by omega))
  have hhalf : (1 : ℝ) / 2 ≤ betaCDF a b M := by
    rw [hMval]
    have h1 : (1 : ℝ) = (1 / beta (a : ℝ) (b : ℝ)) *
        ((∫ x in (0 : ℝ)..M, f x) + (∫ x in M..(1 : ℝ), f x)) := by
      rw [hsplit]; exact htot
    nlinarith [one_div_pos.mpr hbpos]
  linarith

private lemma binomTailGe_at_mean_ge_half (n k : ℕ) (hn : 1 ≤ n) (hkn : k ≤ n) :
    (1 : ℝ) / 2 ≤ binomTailGe n ((k : ℝ) / (n : ℝ)) k := by
  by_cases hk0 : k = 0
  · subst hk0
    unfold binomTailGe
    have hf : (Finset.range (n + 1)).filter (fun j : ℕ => 0 ≤ j) = Finset.range (n + 1) := by
      ext j; simp
    rw [hf, binomPMF_sum_eq_one]; norm_num
  by_cases hle : 2 * k ≤ n
  · exact binomTailGe_at_mean_ge_half_left n k (Nat.one_le_iff_ne_zero.mpr hk0) hle
  · exact binomTailGe_at_mean_ge_half_right n k (not_le.mp hle) hkn

private lemma binomCDF_at_mean_ge_half (n k : ℕ) (hn : 1 ≤ n) (hkn : k ≤ n) :
    (1 : ℝ) / 2 ≤ binomCDF n ((k : ℝ) / (n : ℝ)) (k : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := binomTailGe_at_mean_ge_half n (n - k) hn (Nat.sub_le n k)
  rw [binomCDF_symm_tail n _ (Nat.sub_le n k), Nat.sub_sub_self hkn] at h
  have hp : 1 - ((n - k : ℕ) : ℝ) / (n : ℝ) = (k : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub hkn]; field_simp; ring
  rwa [hp] at h

/-- Proof of Fact 2 (Jogdeo-Samuels: median of Binomial(n,p) is floor(np) or ceil(np)). -/
theorem aux_proof_10 : aux_stmt_10 := by
  intro n p hp0 hp1
  by_cases hn0 : n = 0
  · subst hn0; left
    simp only [isBinomMedian, Nat.cast_zero, zero_mul, Nat.floor_zero, binomCDF, binomTailGe,
      Nat.zero_add, Finset.range_one, binomPMF, Nat.choose_self, Nat.cast_one, pow_zero,
      mul_one, Nat.sub_self, Finset.filter_singleton, if_true, Finset.sum_singleton,
      le_refl, forall_eq]
    norm_num
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set k := Nat.floor ((n : ℝ) * p)
  have hkn : k ≤ n := Nat.floor_le_of_le (by nlinarith)
  have hkp : (k : ℝ) / (n : ℝ) ≤ p := (div_le_iff₀ hnpos).mpr (by
    linarith [Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp0)])
  have hge_k : (1 : ℝ) / 2 ≤ binomTailGe n p k :=
    (binomTailGe_at_mean_ge_half n k hn hkn).trans
      (binomTailGe_mono_p n k (by positivity) hkp hp1)
  by_cases hle_k : (1 : ℝ) / 2 ≤ binomCDF n p (k : ℝ)
  · left; exact ⟨hle_k, hge_k⟩
  · right
    have hk_lt_n : k < n := by
      by_contra h
      have heq : k = n := by omega
      rw [heq, binomCDF_eq_one_of_le n p le_rfl] at hle_k; norm_num at hle_k
    have hceil : Nat.ceil ((n : ℝ) * p) = k + 1 := by
      have hgt : (k : ℝ) < (n : ℝ) * p := by
        by_contra h; push_neg at h
        have heq : p = (k : ℝ) / (n : ℝ) := by
          have h1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hp0)
          rw [eq_div_iff (ne_of_gt hnpos)]; linarith
        rw [heq] at hle_k
        exact hle_k (binomCDF_at_mean_ge_half n k hn hkn)
      exact (Nat.ceil_eq_iff (by omega)).mpr ⟨by simpa using hgt,
        by simpa using le_of_lt (Nat.lt_floor_add_one ((n : ℝ) * p))⟩
    rw [hceil]
    have hpk1 : p ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hnpos).mpr (by
        have := Nat.lt_floor_add_one ((n : ℝ) * p); push_cast; linarith)
    refine ⟨?_, ?_⟩
    · exact (binomCDF_at_mean_ge_half n (k + 1) hn (by omega)).trans
        (binomCDF_anti_p n _ hp0 hpk1 (by rw [div_le_one hnpos]; exact_mod_cast (by omega)))
    · have ht := one_sub_binomCDF_nat_eq_tailGe n p k
      linarith

private lemma binomCDF_ge_half_of_ceil_le (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s : ℕ} (hs : Nat.ceil ((n : ℝ) * p) ≤ s) : (1 : ℝ) / 2 ≤ binomCDF n p (s : ℝ) := by
  have hfl : Nat.floor ((n : ℝ) * p) ≤ Nat.ceil ((n : ℝ) * p) :=
    Nat.floor_le_ceil ((n : ℝ) * p)
  rcases aux_proof_10 n p hp0 hp1 with h | h
  · exact h.1.trans (binomCDF_mono_x n hp0 hp1 (Nat.cast_le.mpr (hfl.trans hs)))
  · exact h.1.trans (binomCDF_mono_x n hp0 hp1 (Nat.cast_le.mpr hs))

-- Fact 3 (aux_stmt_11): Martingale Chernoff-Hoeffding via convexity of exp
private lemma bernoulli_mgf_centered_le {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (t : ℝ) :
    Real.exp (-t * μ) * ((1 - μ) + μ * Real.exp t) ≤ Real.exp (t ^ 2 / 8) := by
  let p : unitInterval := ⟨μ, hμ0, hμ1⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let X : Bool → ℝ := fun b => if b then 1 else 0
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := X) (a := 0) (b := 1)
    (Measurable.aemeasurable (by measurability))
    (ae_of_all _ fun b => by cases b <;> simp [X])
  have hmean : (∫ b, X b ∂P) = μ := by
    simp [P, X, p, integral_bernoulliMeasure]
  have hmgf := hsub.mgf_le t
  rw [hmean] at hmgf
  have hval : mgf (fun b => X b - μ) P t = Real.exp (-t * μ) * ((1 - μ) + μ * Real.exp t) := by
    unfold mgf
    simp only [P, integral_bernoulliMeasure, X, p]
    simp only [↓reduceIte, Bool.false_eq_true]
    have e1 : Real.exp (t * (1 - μ)) = Real.exp (-t * μ) * Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (t * (0 - μ)) = Real.exp (-t * μ) := by
      congr 1; ring
    rw [e1, e2]; ring
  rw [hval] at hmgf
  have hc : (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 4 : ℝ≥0) := by
    ext; simp [NNReal.coe_div, NNReal.coe_pow]; norm_num
  rw [hc] at hmgf
  convert hmgf using 2
  push_cast; ring

-- === MODULE: M02_Part.lean ===
/-- Proof of Fact 3 (Azuma-Hoeffding / Martingale Chernoff-Hoeffding bounds). -/
theorem aux_proof_11 : aux_stmt_11 := by
  intro Ω mΩ P _ ℱ n hn μ X hadapt hbdd hmean0 hcond a ha
  have hμ0 : 0 ≤ μ := by
    rw [← hmean0]
    exact integral_nonneg fun ω => (hbdd 0 hn ω).1
  have hμ1 : μ ≤ 1 := by
    rw [← hmean0]
    calc ∫ ω, X 0 ω ∂P ≤ ∫ _, (1 : ℝ) ∂P :=
          integral_mono (Integrable.of_mem_Icc 0 1
            ((hadapt 0 hn).mono (ℱ.le 0)).aemeasurable (ae_of_all _ (hbdd 0 hn)))
            (integrable_const 1) fun ω => (hbdd 0 hn ω).2
      _ = 1 := by simp
  have hmgf_bound : ∀ (t : ℝ) (k : ℕ), k ≤ n →
      (∫ ω, Real.exp (t * ∑ i ∈ Finset.range k, (X i ω - μ)) ∂P) ≤
        Real.exp ((k : ℝ) * t ^ 2 / 8) := by
    intro t k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hklt : k < n := by omega
      have hconv : ∀ ω, Real.exp (t * (X k ω - μ)) ≤
          Real.exp (-t * μ) * ((1 - X k ω) + X k ω * Real.exp t) := by
        intro ω
        have hxb := hbdd k hklt ω
        have heq : t * (X k ω - μ) = -t * μ + ((1 - X k ω) * 0 + X k ω * t) := by ring
        rw [heq, Real.exp_add]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
        simpa [Real.exp_zero, smul_eq_mul] using
          convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
            (sub_nonneg.mpr hxb.2) hxb.1 (by ring)
      have hsum_meas : ∀ j ≤ n, StronglyMeasurable[mΩ]
          (fun ω => ∑ i ∈ Finset.range j, (X i ω - μ)) := fun j hj =>
        Finset.stronglyMeasurable_fun_sum _ fun i hi =>
          ((hadapt i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)).mono (ℱ.le i)).sub
            stronglyMeasurable_const
      have hsum_bdd : ∀ j ≤ n, ∀ ω, |∑ i ∈ Finset.range j, (X i ω - μ)| ≤ (j : ℝ) := by
        intro j hj ω
        calc |∑ i ∈ Finset.range j, (X i ω - μ)|
            ≤ ∑ i ∈ Finset.range j, |X i ω - μ| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
              have hb := hbdd i (lt_of_lt_of_le (Finset.mem_range.mp hi) hj) ω
              exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
          _ = (j : ℝ) := by simp
      have hexp_int : ∀ j ≤ n,
          Integrable (fun ω => Real.exp (t * ∑ i ∈ Finset.range j, (X i ω - μ))) P := by
        intro j hj
        refine Integrable.of_bound ((Real.continuous_exp.comp_stronglyMeasurable
          ((hsum_meas j hj).const_mul t)).aestronglyMeasurable) (Real.exp (|t| * (j : ℝ))) ?_
        refine ae_of_all _ fun ω => ?_
        rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsum_bdd j hj ω) (abs_nonneg t)))
      have hXk_int : Integrable (X k) P :=
        Integrable.of_mem_Icc 0 1 ((hadapt k hklt).mono (ℱ.le k)).aemeasurable
          (ae_of_all _ (hbdd k hklt))
      cases k with
      | zero =>
        simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_one, one_mul]
        calc ∫ ω, Real.exp (t * (X 0 ω - μ)) ∂P
            ≤ ∫ ω, Real.exp (-t * μ) * ((1 - X 0 ω) + X 0 ω * Real.exp t) ∂P :=
              integral_mono (by simpa using hexp_int 1 hk)
                (((integrable_const 1).sub hXk_int).add (hXk_int.mul_const _) |>.const_mul _) hconv
          _ = Real.exp (-t * μ) * ((1 - μ) + μ * Real.exp t) := by
              rw [integral_const_mul]
              congr 1
              rw [show (fun ω => 1 - X 0 ω + X 0 ω * Real.exp t) =
                  (fun ω => (1 - X 0 ω) + X 0 ω * Real.exp t) from rfl,
                integral_add (f := fun ω => 1 - X 0 ω) (g := fun ω => X 0 ω * Real.exp t)
                  ((integrable_const 1).sub hXk_int) (hXk_int.mul_const _),
                integral_sub (integrable_const 1) hXk_int, integral_mul_const,
                integral_const, hmean0]; simp
          _ ≤ Real.exp (t ^ 2 / 8) := bernoulli_mgf_centered_le hμ0 hμ1 t
      | succ m =>
        let S : Ω → ℝ := fun ω => Real.exp (t * ∑ i ∈ Finset.range (m + 1), (X i ω - μ))
        have hS_meas_m : StronglyMeasurable[ℱ m] S := by
          refine Real.continuous_exp.comp_stronglyMeasurable ?_
          refine (Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_).const_mul t
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          exact ((hadapt i (by omega)).mono (ℱ.mono him)).sub stronglyMeasurable_const
        have hS_nn : ∀ ω, 0 ≤ S ω := fun ω => le_of_lt (Real.exp_pos _)
        have hS_int : Integrable S P := hexp_int (m + 1) (by omega)
        have hS_bdd : ∀ ω, ‖S ω‖ ≤ Real.exp (|t| * ((m + 1 : ℕ) : ℝ)) := fun ω => by
          rw [Real.norm_of_nonneg (hS_nn ω)]
          exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsum_bdd (m + 1) (by omega) ω) (abs_nonneg t)))
        have hSX_int : Integrable (fun ω => S ω * X (m + 1) ω) P :=
          (hS_int.mul_const (1 : ℝ)).mono'
            (hS_int.aestronglyMeasurable.mul
              ((hadapt (m + 1) hklt).mono (ℱ.le (m + 1))).aestronglyMeasurable)
            (ae_of_all _ fun ω => by
              rw [norm_mul, Real.norm_of_nonneg (hS_nn ω),
                  Real.norm_of_nonneg (hbdd (m + 1) hklt ω).1, mul_one]
              simpa [mul_one] using mul_le_mul_of_nonneg_left (hbdd (m + 1) hklt ω).2 (hS_nn ω))
        have hpull : (∫ ω, S ω * X (m + 1) ω ∂P) = ∫ ω, S ω * μ ∂P := by
          rw [← integral_condExp (ℱ.le m)]
          refine integral_congr_ae ?_
          have h1 := condExp_mul_of_stronglyMeasurable_left hS_meas_m hSX_int hXk_int
          filter_upwards [h1, hcond m hklt] with ω hω1 hω2
          change P[S * X (m + 1) | ℱ m] ω = S ω * μ
          rw [hω1]; exact congrArg (S ω * ·) hω2
        have hrhs_int : Integrable (fun ω =>
            S ω * (Real.exp (-t * μ) * ((1 - X (m + 1) ω) + X (m + 1) ω * Real.exp t))) P := by
          have : (fun ω => S ω * (Real.exp (-t * μ) * ((1 - X (m + 1) ω) + X (m + 1) ω * Real.exp t))) =
              (fun ω => Real.exp (-t * μ) * (S ω + (Real.exp t - 1) * (S ω * X (m + 1) ω))) := by
            ext ω; ring
          rw [this]
          exact (hS_int.add (hSX_int.const_mul _)).const_mul _
        calc ∫ ω, Real.exp (t * ∑ i ∈ Finset.range (m + 2), (X i ω - μ)) ∂P
            = ∫ ω, S ω * Real.exp (t * (X (m + 1) ω - μ)) ∂P := by
              refine integral_congr_ae (ae_of_all _ fun ω => ?_)
              dsimp only [S]
              rw [Finset.sum_range_succ, mul_add, Real.exp_add]
          _ ≤ ∫ ω, S ω * (Real.exp (-t * μ) * ((1 - X (m + 1) ω) + X (m + 1) ω * Real.exp t)) ∂P :=
              integral_mono ((hexp_int (m + 2) hk).congr (ae_of_all _ fun ω => by
                dsimp only [S]; rw [Finset.sum_range_succ, mul_add, Real.exp_add])) hrhs_int fun ω =>
                mul_le_mul_of_nonneg_left (hconv ω) (hS_nn ω)
          _ = Real.exp (-t * μ) * ((∫ ω, S ω ∂P) + (Real.exp t - 1) * (∫ ω, S ω * X (m + 1) ω ∂P)) := by
              have : (fun ω => S ω * (Real.exp (-t * μ) * ((1 - X (m + 1) ω) + X (m + 1) ω * Real.exp t))) =
                  (fun ω => Real.exp (-t * μ) * (S ω + (Real.exp t - 1) * (S ω * X (m + 1) ω))) := by
                ext ω; ring
              rw [this, integral_const_mul, integral_add hS_int (hSX_int.const_mul _),
                  integral_const_mul]
          _ = Real.exp (-t * μ) * ((1 - μ) + μ * Real.exp t) * ∫ ω, S ω ∂P := by
              rw [hpull, integral_mul_const]; ring
          _ ≤ Real.exp (t ^ 2 / 8) * Real.exp (((m + 1 : ℕ) : ℝ) * t ^ 2 / 8) :=
              mul_le_mul (bernoulli_mgf_centered_le hμ0 hμ1 t) (ih (by omega))
                (integral_nonneg hS_nn) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (((m + 2 : ℕ) : ℝ) * t ^ 2 / 8) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
  have htail : ∀ (t : ℝ), 0 ≤ t →
      P.real {ω | a ≤ ∑ i ∈ Finset.range n, (X i ω - μ)} ≤
        Real.exp (-t * a + (n : ℝ) * t ^ 2 / 8) := by
    intro t ht
    have hsum_meas : StronglyMeasurable[mΩ]
        (fun ω => ∑ i ∈ Finset.range n, (X i ω - μ)) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi =>
        ((hadapt i (Finset.mem_range.mp hi)).mono (ℱ.le i)).sub stronglyMeasurable_const
    have hint : Integrable (fun ω => Real.exp (t * ∑ i ∈ Finset.range n, (X i ω - μ))) P := by
      refine Integrable.of_bound ((Real.continuous_exp.comp_stronglyMeasurable
        (hsum_meas.const_mul t)).aestronglyMeasurable) (Real.exp (t * (n : ℝ))) ?_
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)
      calc ∑ i ∈ Finset.range n, (X i ω - μ)
          ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
            linarith [(hbdd i (Finset.mem_range.mp hi) ω).2]
        _ = (n : ℝ) := by simp
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω => le_of_lt (Real.exp_pos _))
      hint (Real.exp (t * a))
    have hsub : {ω | a ≤ ∑ i ∈ Finset.range n, (X i ω - μ)} ⊆
        {ω | Real.exp (t * a) ≤ Real.exp (t * ∑ i ∈ Finset.range n, (X i ω - μ))} :=
      fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
    have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (le_of_lt (Real.exp_pos (t * a)))).trans
      (hmarkov.trans (hmgf_bound t n le_rfl))
    rw [Real.exp_add]
    calc P.real {ω | a ≤ ∑ i ∈ Finset.range n, (X i ω - μ)}
        = Real.exp (-t * a) * (Real.exp (t * a) *
            P.real {ω | a ≤ ∑ i ∈ Finset.range n, (X i ω - μ)}) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-t * a) * Real.exp ((n : ℝ) * t ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set t := 4 * a / (n : ℝ)
  have ht : 0 ≤ t := by positivity
  constructor
  · have h := htail t ht
    have hset : {ω | (n : ℝ) * μ + a ≤ ∑ i ∈ Finset.range n, X i ω} =
        {ω | a ≤ ∑ i ∈ Finset.range n, (X i ω - μ)} := by
      ext ω; simp only [Set.mem_setOf_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]; constructor <;> intro h <;> linarith
    rw [hset]
    convert h using 2; dsimp [t]; field_simp; ring
  · have h := htail t ht -- symmetry via Y_i = 1 - X_i
    have hmgf_neg := hmgf_bound (-t) n le_rfl
    have hsum_meas : StronglyMeasurable[mΩ]
        (fun ω => ∑ i ∈ Finset.range n, (X i ω - μ)) :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi =>
        ((hadapt i (Finset.mem_range.mp hi)).mono (ℱ.le i)).sub stronglyMeasurable_const
    have hint : Integrable (fun ω => Real.exp ((-t) * ∑ i ∈ Finset.range n, (X i ω - μ))) P := by
      refine Integrable.of_bound ((Real.continuous_exp.comp_stronglyMeasurable
        (hsum_meas.const_mul (-t))).aestronglyMeasurable) (Real.exp (t * (n : ℝ))) ?_
      refine ae_of_all _ fun ω => ?_
      rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      refine Real.exp_le_exp.mpr ?_
      have : -∑ i ∈ Finset.range n, (X i ω - μ) ≤ (n : ℝ) := by
        rw [← Finset.sum_neg_distrib]
        calc ∑ i ∈ Finset.range n, -(X i ω - μ)
            ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i hi => by
              linarith [(hbdd i (Finset.mem_range.mp hi) ω).1]
          _ = (n : ℝ) := by simp
      nlinarith
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun ω => le_of_lt (Real.exp_pos _)) hint (Real.exp (t * a))
    have hsub : {ω | ∑ i ∈ Finset.range n, X i ω ≤ (n : ℝ) * μ - a} ⊆
        {ω | Real.exp (t * a) ≤ Real.exp ((-t) * ∑ i ∈ Finset.range n, (X i ω - μ))} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at hω ⊢
      exact Real.exp_le_exp.mpr (by nlinarith)
    have h1 := (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (le_of_lt (Real.exp_pos (t * a)))).trans
      (hmarkov.trans hmgf_neg)
    have hfin : P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ (n : ℝ) * μ - a} ≤
        Real.exp (-t * a + (n : ℝ) * (-t) ^ 2 / 8) := by
      rw [Real.exp_add]
      calc P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ (n : ℝ) * μ - a}
          = Real.exp (-t * a) * (Real.exp (t * a) *
              P.real {ω | ∑ i ∈ Finset.range n, X i ω ≤ (n : ℝ) * μ - a}) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
        _ ≤ Real.exp (-t * a) * Real.exp ((n : ℝ) * (-t) ^ 2 / 8) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
    convert hfin using 2; dsimp [t]; field_simp; ring

-- Binomial measure identification & Lemma 6 (aux_stmt_8)
private lemma binomCDF_eq_pi_measure (n : ℕ) (p : unitInterval) (x : ℝ) :
    let P : Measure (Fin n → Bool) := Measure.pi fun _ => bernoulliMeasure true false p
    binomCDF n (p : ℝ) x = P.real {w | (∑ i : Fin n, if w i then (1 : ℝ) else 0) ≤ x} := by
  intro P
  haveI : IsProbabilityMeasure P := inferInstance
  have hcard : ∀ w : Fin n → Bool,
      (∑ i : Fin n, if w i then (1 : ℝ) else 0) =
      (((Finset.univ : Finset (Fin n)).filter (fun i => w i = true)).card : ℝ) := by
    intro w; simp [Finset.sum_boole]
  have hpmf : ∀ k : ℕ, P.real {w | ((Finset.univ : Finset (Fin n)).filter (fun i => w i = true)).card = k} =
      binomPMF n (p : ℝ) k := by
    intro k
    have hdisj : {w : Fin n → Bool | (Finset.univ.filter fun i => w i = true).card = k} =
        ⋃ (A ∈ (Finset.univ : Finset (Fin n)).powersetCard k),
          {w : Fin n → Bool | (Finset.univ.filter fun i => w i = true) = A} := by
      ext w; simp [Finset.mem_powersetCard]
    rw [hdisj]
    have hpw : ((Finset.univ : Finset (Fin n)).powersetCard k : Set (Finset (Fin n))).PairwiseDisjoint
        (fun A => {w : Fin n → Bool | (Finset.univ.filter fun i => w i = true) = A}) := by
      intro A _ B _ hAB
      exact Set.disjoint_left.mpr fun w hA hB => hAB (hA.symm.trans hB)
    rw [measureReal_biUnion_finset hpw (fun _ _ => MeasurableSet.of_discrete)]
    have hsing : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        P.real {w | (Finset.univ.filter fun i => w i = true) = A} =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (n - k) := by
      intro A hA
      have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
      have heq : {w : Fin n → Bool | (Finset.univ.filter fun i => w i = true) = A} =
          Set.univ.pi (fun i : Fin n => if i ∈ A then {true} else {false}) := by
        ext w; simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
        constructor
        · intro h i
          by_cases hi : i ∈ A
          · simp only [if_pos hi, Set.mem_singleton_iff]
            have := Finset.ext_iff.mp h i; simpa [hi] using this
          · simp only [if_neg hi, Set.mem_singleton_iff]
            have := Finset.ext_iff.mp h i
            cases hw : w i
            · rfl
            · exfalso; exact hi (by simpa [hw] using this)
        · intro h; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          specialize h i
          by_cases hi : i ∈ A
          · simp only [if_pos hi, Set.mem_singleton_iff] at h; simp [h, hi]
          · simp only [if_neg hi, Set.mem_singleton_iff] at h; simp [h, hi]
      rw [heq, Measure.real, Measure.pi_pi]
      rw [ENNReal.toReal_prod]
      have hval : ∀ i : Fin n,
          (bernoulliMeasure true false p (if i ∈ A then {true} else {false})).toReal =
          if i ∈ A then (p : ℝ) else 1 - (p : ℝ) := by
        intro i; by_cases hi : i ∈ A
        · simp [hi, bernoulliMeasure_apply, p.2.1]
        · simp [hi, bernoulliMeasure_apply, sub_nonneg.mpr p.2.2]
      simp_rw [hval]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hc1 : (Finset.univ.filter (· ∈ A)).card = k := by
        simpa [Finset.filter_mem_eq_inter] using hAcard
      have hc2 : (Finset.univ.filter (· ∉ A)).card = n - k := by
        have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := (· ∈ A))
        simp only [Finset.card_univ, Fintype.card_fin] at htot; omega
      rw [hc1, hc2]
    rw [Finset.sum_congr rfl hsing, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold binomPMF; ring
  have hpart : {w : Fin n → Bool | (∑ i : Fin n, if w i then (1 : ℝ) else 0) ≤ x} =
      ⋃ (k ∈ (Finset.range (n + 1)).filter (fun k : ℕ => (k : ℝ) ≤ x)),
        {w : Fin n → Bool | (Finset.univ.filter fun i => w i = true).card = k} := by
    ext w; simp only [Set.mem_setOf_eq, hcard, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨(Finset.univ.filter fun i => w i = true).card, ⟨?_, h⟩, rfl⟩
      have := Finset.card_le_univ (Finset.univ.filter fun i : Fin n => w i = true)
      simp only [Fintype.card_fin] at this; omega
    · rintro ⟨k, ⟨_, hkx⟩, rfl⟩; exact hkx
  rw [hpart, measureReal_biUnion_finset
    (fun k₁ _ k₂ _ hne => Set.disjoint_left.mpr fun w h1 h2 => by
      simp only [Set.mem_setOf_eq] at h1 h2; exact hne (h1.symm.trans h2))
    (fun _ _ => MeasurableSet.of_discrete)]
  unfold binomCDF
  exact Finset.sum_congr rfl fun k _ => (hpmf k).symm

/-- Proof of Lemma 6 (Binomial Chernoff-Hoeffding tail bounds). -/
theorem aux_proof_8 : aux_stmt_8 := by
  intro n p δ hp0 hp1 hδ
  have hfirst : binomCDF n p ((n : ℝ) * p - (n : ℝ) * δ) ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2) ∧
      1 - binomCDF n p ((n : ℝ) * p + (n : ℝ) * δ) ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, mul_zero, Real.exp_zero]
      exact ⟨by rw [binomCDF_eq_one_of_le 0 p (by norm_num)],
             by rw [binomCDF_eq_one_of_le 0 p (by norm_num)]; norm_num⟩
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    let pu : unitInterval := ⟨p, hp0, hp1⟩
    let P : Measure (Fin n → Bool) := Measure.pi fun _ => bernoulliMeasure true false pu
    haveI : IsProbabilityMeasure P := inferInstance
    let X : Fin n → (Fin n → Bool) → ℝ := fun i w => (if w i then (1 : ℝ) else 0) - p
    have hindep : iIndepFun X P :=
      iIndepFun_pi (μ := fun _ : Fin n => bernoulliMeasure true false pu)
        (X := fun (_ : Fin n) (b : Bool) => (if b then (1 : ℝ) else 0) - p)
        (fun _ => measurable_from_top.aemeasurable)
    have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (X i) (1 / 4 : ℝ≥0) P := by
      intro i _
      have hmap : Measure.map (fun w : Fin n → Bool => if w i then (1 : ℝ) else 0) P =
          Measure.map (fun b : Bool => if b then (1 : ℝ) else 0) (bernoulliMeasure true false pu) := by
        have hproj : Measure.map (Function.eval i) P = bernoulliMeasure true false pu :=
          (measurePreserving_eval (fun _ : Fin n => bernoulliMeasure true false pu) i).map_eq
        rw [← hproj, Measure.map_map measurable_from_top (measurable_pi_apply i)]
        rfl
      have h0 := hasSubgaussianMGF_of_mem_Icc (μ := P)
        (X := fun w : Fin n → Bool => if w i then (1 : ℝ) else 0) (a := 0) (b := 1)
        ((measurable_from_top (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp (measurable_pi_apply i)).aemeasurable
        (ae_of_all _ fun w => by cases w i <;> simp)
      have hmean : ∫ w, (if w i then (1 : ℝ) else 0) ∂P = p := by
        have hm_i : Measurable (fun w : Fin n → Bool => if w i then (1 : ℝ) else 0) :=
          (measurable_from_top (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp (measurable_pi_apply i)
        have := integral_map (μ := P) (φ := fun w : Fin n → Bool => if w i then (1 : ℝ) else 0)
          (f := id) hm_i.aemeasurable aestronglyMeasurable_id
        rw [show (∫ w, (if w i then (1 : ℝ) else 0) ∂P) = ∫ x, id x ∂(Measure.map (fun w : Fin n → Bool => if w i then (1 : ℝ) else 0) P) from this.symm]
        rw [hmap, integral_map measurable_from_top.aemeasurable aestronglyMeasurable_id]
        simp [integral_bernoulliMeasure, pu]
      rw [hmean] at h0
      have hc : (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 4 : ℝ≥0) := by
        ext; simp [NNReal.coe_div, NNReal.coe_pow]; norm_num
      rwa [hc] at h0
    have hε : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlow : binomCDF n p ((n : ℝ) * p - (n : ℝ) * δ) ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
      rw [binomCDF_eq_pi_measure n pu _]
      have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (X := fun i w => -X i w)
        (hindep.comp (fun _ => Neg.neg) (fun _ => measurable_neg))
        (s := Finset.univ) (fun i hi => (hsubG i hi).neg) hε
      have hset : {w : Fin n → Bool | (∑ i : Fin n, if w i then (1 : ℝ) else 0) ≤ (n : ℝ) * p - (n : ℝ) * δ} =
          {w : Fin n → Bool | (n : ℝ) * δ ≤ ∑ i ∈ Finset.univ, -X i w} := by
        ext w; simp only [Set.mem_setOf_eq, X, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        constructor <;> intro hh <;> linarith
      rw [hset]
      refine h.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one]
      congr 1; push_cast; field_simp; ring
    have hhigh : 1 - binomCDF n p ((n : ℝ) * p + (n : ℝ) * δ) ≤ Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
      rw [binomCDF_eq_pi_measure n pu _]
      have hc : 1 - P.real {w | (∑ i : Fin n, if w i then (1 : ℝ) else 0) ≤ (n : ℝ) * p + (n : ℝ) * δ} =
          P.real {w | (n : ℝ) * p + (n : ℝ) * δ < ∑ i : Fin n, if w i then (1 : ℝ) else 0} := by
        have hcomp := probReal_compl_eq_one_sub (μ := P)
          (s := {w : Fin n → Bool | (∑ i : Fin n, if w i then (1 : ℝ) else 0) ≤ (n : ℝ) * p + (n : ℝ) * δ})
          MeasurableSet.of_discrete
        have heq : {w : Fin n → Bool | (∑ i : Fin n, if w i then (1 : ℝ) else 0) ≤ (n : ℝ) * p + (n : ℝ) * δ}ᶜ =
            {w | (n : ℝ) * p + (n : ℝ) * δ < ∑ i : Fin n, if w i then (1 : ℝ) else 0} := by
          ext w; simp [not_le]
        rw [heq] at hcomp; linarith
      rw [hc]
      have hsub : {w : Fin n → Bool | (n : ℝ) * p + (n : ℝ) * δ < ∑ i : Fin n, if w i then (1 : ℝ) else 0} ⊆
          {w : Fin n → Bool | (n : ℝ) * δ ≤ ∑ i ∈ Finset.univ, X i w} := by
        intro w hw; simp only [Set.mem_setOf_eq, X, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw ⊢; linarith
      refine (measureReal_mono hsub).trans ?_
      have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG hε
      refine h.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
        NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one]
      congr 1; push_cast; field_simp; ring
    exact ⟨hlow, hhigh⟩
  refine ⟨hfirst.1, hfirst.2, ?_⟩
  rw [← Real.exp_sub]
  by_cases hn0 : n = 0
  · subst hn0
    have hnn := binomCDF_nonneg 1 hp0 hp1 0
    have hge1 : (1 : ℝ) ≤ Real.exp (4 * δ - 2 * 0 * δ ^ 2) :=
      Real.one_le_exp (by linarith)
    simp only [Nat.cast_zero, zero_mul, add_zero]
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  by_cases h1 : (n : ℝ) * δ < 1
  · have hge : 0 ≤ 4 * δ - 2 * (n : ℝ) * δ ^ 2 := by nlinarith
    have hnn := binomCDF_nonneg (n + 1) hp0 hp1 ((n : ℝ) * p + (n : ℝ) * δ)
    linarith [Real.one_le_exp hge]
  · push_neg at h1
    set δ' := δ - 1 / (n : ℝ)
    have hδ' : 0 ≤ δ' := by
      dsimp [δ']; rw [sub_nonneg, div_le_iff₀ hnpos]; linarith
    have hprev := binomCDF_succ_ge_prev n hp0 hp1 ((n : ℝ) * p + (n : ℝ) * δ)
    have heq : (n : ℝ) * p + (n : ℝ) * δ - 1 = (n : ℝ) * p + (n : ℝ) * δ' := by
      dsimp [δ']; field_simp; ring
    rw [heq] at hprev
    have h2 : 1 - binomCDF n p ((n : ℝ) * p + (n : ℝ) * δ') ≤ Real.exp (-2 * (n : ℝ) * δ' ^ 2) := by
      -- reuse proof above for δ'
      let pu : unitInterval := ⟨p, hp0, hp1⟩
      let P : Measure (Fin n → Bool) := Measure.pi fun _ => bernoulliMeasure true false pu
      haveI : IsProbabilityMeasure P := inferInstance
      let X : Fin n → (Fin n → Bool) → ℝ := fun i w => (if w i then (1 : ℝ) else 0) - p
      have hindep : iIndepFun X P :=
        iIndepFun_pi (μ := fun _ : Fin n => bernoulliMeasure true false pu)
          (X := fun (_ : Fin n) (b : Bool) => (if b then (1 : ℝ) else 0) - p)
          (fun _ => measurable_from_top.aemeasurable)
      have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (X i) (1 / 4 : ℝ≥0) P := by
        intro i _
        have hmap : Measure.map (fun w : Fin n → Bool => if w i then (1 : ℝ) else 0) P =
            Measure.map (fun b : Bool => if b then (1 : ℝ) else 0) (bernoulliMeasure true false pu) := by
          have hproj : Measure.map (Function.eval i) P = bernoulliMeasure true false pu :=
            (measurePreserving_eval (fun _ : Fin n => bernoulliMeasure true false pu) i).map_eq
          rw [← hproj, Measure.map_map measurable_from_top (measurable_pi_apply i)]
          rfl
        have h0 := hasSubgaussianMGF_of_mem_Icc (μ := P)
          (X := fun w : Fin n → Bool => if w i then (1 : ℝ) else 0) (a := 0) (b := 1)
          ((measurable_from_top (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp (measurable_pi_apply i)).aemeasurable
          (ae_of_all _ fun w => by cases w i <;> simp)
        have hmean : ∫ w, (if w i then (1 : ℝ) else 0) ∂P = p := by
          have hm_i : Measurable (fun w : Fin n → Bool => if w i then (1 : ℝ) else 0) :=
            (measurable_from_top (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp (measurable_pi_apply i)
          have := integral_map (μ := P) (φ := fun w : Fin n → Bool => if w i then (1 : ℝ) else 0)
            (f := id) hm_i.aemeasurable aestronglyMeasurable_id
          rw [show (∫ w, (if w i then (1 : ℝ) else 0) ∂P) = ∫ x, id x ∂(Measure.map (fun w : Fin n → Bool => if w i then (1 : ℝ) else 0) P) from this.symm]
          rw [hmap, integral_map (Measurable.aemeasurable (by measurability)) aestronglyMeasurable_id]
          simp [integral_bernoulliMeasure, pu]
        rw [hmean] at h0
        have hc : (‖(1 : ℝ) - 0‖₊ / 2 : ℝ≥0) ^ 2 = (1 / 4 : ℝ≥0) := by
          ext; simp [NNReal.coe_div, NNReal.coe_pow]; norm_num
        rwa [hc] at h0
      rw [binomCDF_eq_pi_measure n pu _]
      have hcomp := probReal_compl_eq_one_sub (μ := P)
        (s := {w : Fin n → Bool | (∑ i : Fin n, if w i then (1 : ℝ) else 0) ≤ (n : ℝ) * p + (n : ℝ) * δ'})
        MeasurableSet.of_discrete
      have hce : {w : Fin n → Bool | (∑ i : Fin n, if w i then (1 : ℝ) else 0) ≤ (n : ℝ) * p + (n : ℝ) * δ'}ᶜ =
          {w | (n : ℝ) * p + (n : ℝ) * δ' < ∑ i : Fin n, if w i then (1 : ℝ) else 0} := by
        ext w; simp [not_le]
      rw [hce] at hcomp
      have hsub : {w : Fin n → Bool | (n : ℝ) * p + (n : ℝ) * δ' < ∑ i : Fin n, if w i then (1 : ℝ) else 0} ⊆
          {w : Fin n → Bool | (n : ℝ) * δ' ≤ ∑ i ∈ Finset.univ, X i w} := by
        intro w hw; simp only [Set.mem_setOf_eq, X, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw ⊢; linarith
      have hm := (measureReal_mono hsub (measure_ne_top P _)).trans
        (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG (mul_nonneg (Nat.cast_nonneg n) hδ'))
      have hm' : P.real {w | (n : ℝ) * p + (n : ℝ) * δ' < ∑ i : Fin n, if w i then (1 : ℝ) else 0} ≤
          Real.exp (-2 * (n : ℝ) * δ' ^ 2) := by
        refine hm.trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
          NNReal.coe_natCast, NNReal.coe_div, NNReal.coe_one]
        congr 1; push_cast; field_simp; ring
      linarith
    have hexp : -2 * (n : ℝ) * δ' ^ 2 ≤ 4 * δ - 2 * (n : ℝ) * δ ^ 2 := by
      dsimp [δ']; field_simp; nlinarith
    exact (by linarith : 1 - binomCDF (n + 1) p ((n : ℝ) * p + (n : ℝ) * δ) ≤
      1 - binomCDF n p ((n : ℝ) * p + (n : ℝ) * δ')).trans (h2.trans (Real.exp_le_exp.mpr hexp))

-- =========================================================================
-- Part 4: Lemmas 1 and 3 (claims 3 and 5)
-- =========================================================================

private lemma tsum_nat_mul_pow_mul_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' k : ℕ, (k : ℝ) * (q ^ k * (1 - q))) = q / (1 - q) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := q) (by rwa [Real.norm_of_nonneg hq0])
  have h2 := h1.mul_right (1 - q)
  have heq : (fun k : ℕ => (k : ℝ) * q ^ k * (1 - q)) = (fun k : ℕ => (k : ℝ) * (q ^ k * (1 - q))) := by
    ext k; ring
  rw [heq] at h2
  rw [h2.tsum_eq]
  have hpos : 1 - q ≠ 0 := by linarith
  field_simp

/-- Proof of Lemma 1 (expected value of geometric waiting time `X(j, s, y)` in `ℝ≥0∞`). -/
theorem prove_claim_3 : claim_3 := by
  intro j s hsj y hy0 hy1
  unfold geomTrialsExpENN
  have hbb := aux_proof_9 (s + 1) (j - s + 1) (by omega) (by omega) y hy0 hy1
  have hlen : s + 1 + (j - s + 1) - 1 = j + 1 := by omega
  rw [hlen, Nat.add_sub_cancel] at hbb
  set q := betaCDF (s + 1) (j - s + 1) y
  have hq0 : 0 ≤ q := betaCDF_nonneg _ _ _
  have hq1 : q ≤ 1 := betaCDF_le_one _ _ (by omega) (by omega) _
  have hp : binomCDF (j + 1) y (s : ℝ) = 1 - q := by linarith
  rw [hp]
  by_cases hq_eq : 1 ≤ q
  · have hqis : q = 1 := le_antisymm hq1 hq_eq
    simp [hqis]
  · have hqlt : q < 1 := not_le.mp hq_eq
    have hppos : 0 < 1 - q := sub_pos.mpr hqlt
    dsimp only; rw [if_neg hq_eq, add_zero]
    have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * (q ^ k * (1 - q)) := fun k =>
      mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (pow_nonneg hq0 k) (le_of_lt hppos))
    have hs : Summable (fun k : ℕ => (k : ℝ) * (q ^ k * (1 - q))) := by
      have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := q)
        (by rwa [Real.norm_of_nonneg hq0])).mul_right (1 - q)
      convert h1.summable using 1; ext k; ring
    have hcast : (∑' k : ℕ, (k : ℝ≥0∞) * ENNReal.ofReal (q ^ k * (1 - q))) =
        ENNReal.ofReal (∑' k : ℕ, (k : ℝ) * (q ^ k * (1 - q))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
      congr 1; ext k
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    rw [hcast, tsum_nat_mul_pow_mul_one_sub hq0 hqlt]
    rw [show (1 : ℝ≥0∞) / ENNReal.ofReal (1 - q) - 1 = ENNReal.ofReal (1 / (1 - q) - 1) by
      rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_div_of_pos hppos,
          ENNReal.ofReal_one]]
    congr 1; field_simp; ring

private lemma geomTrialsTruncExp_nonneg (j s : ℕ) (y : ℝ) (T : ℕ) :
    0 ≤ geomTrialsTruncExp j s y T :=
  Finset.sum_nonneg fun m _ => pow_nonneg (betaCDF_nonneg _ _ _) _

private lemma geomTrialsTruncExp_le_T (j s : ℕ) (y : ℝ) (T : ℕ) :
    geomTrialsTruncExp j s y T ≤ (T : ℝ) := by
  unfold geomTrialsTruncExp
  calc ∑ m ∈ Finset.range T, (betaCDF (s + 1) (j - s + 1) y) ^ (m + 1)
      ≤ ∑ _m ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun m _ =>
        pow_le_one₀ (betaCDF_nonneg _ _ _) (betaCDF_le_one _ _ (by omega) (by omega) _)
    _ = (T : ℝ) := by simp

private lemma geomTrialsTruncExp_le_inv_sub_one {j s : ℕ} (hsj : s ≤ j)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (T : ℕ) :
    geomTrialsTruncExp j s y T ≤ 1 / binomCDF (j + 1) y (s : ℝ) - 1 := by
  have hbb := aux_proof_9 (s + 1) (j - s + 1) (by omega) (by omega) y hy0 (le_of_lt hy1)
  have hlen : s + 1 + (j - s + 1) - 1 = j + 1 := by omega
  rw [hlen, Nat.add_sub_cancel] at hbb
  set q := betaCDF (s + 1) (j - s + 1) y
  have hq0 : 0 ≤ q := betaCDF_nonneg _ _ _
  have hp_eq : binomCDF (j + 1) y (s : ℝ) = 1 - q := by linarith
  have hp_pos : 0 < binomCDF (j + 1) y (s : ℝ) := by
    have hterm : binomPMF (j + 1) y 0 ≤ binomCDF (j + 1) y (s : ℝ) := by
      unfold binomCDF
      refine Finset.single_le_sum (f := fun k => binomPMF (j + 1) y k)
        (fun k _ => binomPMF_nonneg _ hy0 (le_of_lt hy1) k) ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    have h0 : 0 < binomPMF (j + 1) y 0 := by
      unfold binomPMF; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        Nat.sub_zero, one_mul]
      exact pow_pos (sub_pos.mpr hy1) _
    linarith
  have h1q : 0 < 1 - q := by linarith
  rw [hp_eq]
  unfold geomTrialsTruncExp
  have hgeom : ∑ m ∈ Finset.range T, q ^ (m + 1) = q * (1 - q ^ T) / (1 - q) := by
    have hs := geom_sum_eq (x := q) (by linarith) T
    calc ∑ m ∈ Finset.range T, q ^ (m + 1)
        = q * ∑ m ∈ Finset.range T, q ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = q * ((q ^ T - 1) / (q - 1)) := by rw [hs]
      _ = q * (1 - q ^ T) / (1 - q) := by
          have hq1ne : 1 - q ≠ 0 := by linarith
          have hq1ne' : q - 1 ≠ 0 := by linarith
          field_simp [hq1ne, hq1ne']; ring
  change ∑ m ∈ Finset.range T, q ^ (m + 1) ≤ 1 / (1 - q) - 1
  rw [hgeom, show 1 / (1 - q) - 1 = q / (1 - q) by field_simp [ne_of_gt h1q]; ring]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hq0 (sub_le_self 1 (pow_nonneg hq0 T))) (le_of_lt h1q)

private lemma geomTrialsTruncExp_eq_pow_sum {j s : ℕ} (hsj : s ≤ j)
    {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (T : ℕ) :
    geomTrialsTruncExp j s y T =
      ∑ m ∈ Finset.range T, (1 - binomCDF (j + 1) y (s : ℝ)) ^ (m + 1) := by
  unfold geomTrialsTruncExp
  have hbb := aux_proof_9 (s + 1) (j - s + 1) (by omega) (by omega) y hy0 hy1
  have hlen : s + 1 + (j - s + 1) - 1 = j + 1 := by omega
  rw [hlen, Nat.add_sub_cancel] at hbb
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [show betaCDF (s + 1) (j - s + 1) y = 1 - binomCDF (j + 1) y (s : ℝ) by linarith]

private lemma bernoulliKL_pos {y μ₁ : ℝ} (hy0 : 0 < y) (hyμ : y < μ₁) (hμ1 : μ₁ < 1) :
    0 < bernoulliKL y μ₁ := by
  have hpinsker : 2 * (μ₁ - y) ^ 2 ≤ bernoulliKL y μ₁ := by
    have hd : ∀ t ∈ Set.Icc y μ₁,
        HasDerivAt (fun x : ℝ => bernoulliKL y x - 2 * (x - y) ^ 2)
          ((t - y) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hy0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hμ1
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      unfold bernoulliKL
      have hda : HasDerivAt (fun x : ℝ => y * Real.log (y / x)) (y * (-1 / t)) t := by
        have := ((hasDerivAt_const t y).div (hasDerivAt_id t) (ne_of_gt ht0)).log
          (ne_of_gt (div_pos hy0 ht0))
        exact (this.const_mul y).congr_deriv (by dsimp only [id, Pi.div_apply]; field_simp [ne_of_gt ht0, ne_of_gt hy0]; ring)
      have hdb : HasDerivAt (fun x : ℝ => (1 - y) * Real.log ((1 - y) / (1 - x)))
          ((1 - y) * (1 / (1 - t))) t := by
        have hi : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        have := ((hasDerivAt_const t (1 - y)).div hi (ne_of_gt h1t)).log
          (ne_of_gt (div_pos (by linarith) h1t))
        exact (this.const_mul (1 - y)).congr_deriv (by
          dsimp only [id, Pi.div_apply]
          have hne1 : 1 - t ≠ 0 := ne_of_gt h1t
          have hne2 : 1 - y ≠ 0 := by linarith
          field_simp [hne1, hne2]; ring)
      have hdc : HasDerivAt (fun x : ℝ => 2 * (x - y) ^ 2) (4 * (t - y)) t := by
        have hp := (hasDerivAt_pow 2 (t - y)).comp t ((hasDerivAt_id t).sub_const y)
        exact (hp.const_mul 2).congr_deriv (by ring)
      exact ((hda.add hdb).sub hdc).congr_deriv (by
        have hne0 : t ≠ 0 := ne_of_gt ht0
        have hne1 : 1 - t ≠ 0 := ne_of_gt h1t
        field_simp [hne0, hne1]; ring)
    have hmono : MonotoneOn (fun x : ℝ => bernoulliKL y x - 2 * (x - y) ^ 2) (Set.Icc y μ₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc y μ₁) ?_ ?_ ?_
      · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
      · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htm := interior_subset ht
        rw [(hd t htm).deriv]
        have ht0 : 0 < t := lt_of_lt_of_le hy0 htm.1
        have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt htm.2 hμ1)
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr htm.1) (sq_nonneg _))
          (le_of_lt (mul_pos ht0 h1t))
    have h0 := hmono (Set.left_mem_Icc.mpr (le_of_lt hyμ))
      (Set.right_mem_Icc.mpr (le_of_lt hyμ)) (le_of_lt hyμ)
    have hself : bernoulliKL y y = 0 := by
      unfold bernoulliKL
      rw [div_self (ne_of_gt hy0), div_self (by linarith)]; simp
    simp only [hself, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at h0
    linarith
  have : 0 < 2 * (μ₁ - y) ^ 2 := by positivity
  linarith

private lemma bernoulliKL_ge_pinsker {y μ₁ : ℝ} (hy0 : 0 < y) (hyμ : y < μ₁) (hμ1 : μ₁ < 1) :
    2 * (μ₁ - y) ^ 2 ≤ bernoulliKL y μ₁ := by
  have hd : ∀ t ∈ Set.Icc y μ₁,
      HasDerivAt (fun x : ℝ => bernoulliKL y x - 2 * (x - y) ^ 2)
        ((t - y) * (1 - 2 * t) ^ 2 / (t * (1 - t))) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hy0 ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hμ1
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    unfold bernoulliKL
    have hda : HasDerivAt (fun x : ℝ => y * Real.log (y / x)) (y * (-1 / t)) t := by
      have := ((hasDerivAt_const t y).div (hasDerivAt_id t) (ne_of_gt ht0)).log
        (ne_of_gt (div_pos hy0 ht0))
      exact (this.const_mul y).congr_deriv (by dsimp only [id, Pi.div_apply]; field_simp [ne_of_gt ht0, ne_of_gt hy0]; ring)
    have hdb : HasDerivAt (fun x : ℝ => (1 - y) * Real.log ((1 - y) / (1 - x)))
        ((1 - y) * (1 / (1 - t))) t := by
      have hi : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have := ((hasDerivAt_const t (1 - y)).div hi (ne_of_gt h1t)).log
        (ne_of_gt (div_pos (by linarith) h1t))
      exact (this.const_mul (1 - y)).congr_deriv (by
        dsimp only [id, Pi.div_apply]
        have hne1 : 1 - t ≠ 0 := ne_of_gt h1t
        have hne2 : 1 - y ≠ 0 := by linarith
        field_simp [hne1, hne2]; ring)
    have hdc : HasDerivAt (fun x : ℝ => 2 * (x - y) ^ 2) (4 * (t - y)) t := by
      have hp := (hasDerivAt_pow 2 (t - y)).comp t ((hasDerivAt_id t).sub_const y)
      exact (hp.const_mul 2).congr_deriv (by ring)
    exact ((hda.add hdb).sub hdc).congr_deriv (by
      have hne0 : t ≠ 0 := ne_of_gt ht0
      have hne1 : 1 - t ≠ 0 := ne_of_gt h1t
      field_simp [hne0, hne1]; ring)
  have hmono : MonotoneOn (fun x : ℝ => bernoulliKL y x - 2 * (x - y) ^ 2) (Set.Icc y μ₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc y μ₁) ?_ ?_ ?_
    · intro t ht; exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htm := interior_subset ht
      rw [(hd t htm).deriv]
      have ht0 : 0 < t := lt_of_lt_of_le hy0 htm.1
      have h1t : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_lt htm.2 hμ1)
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr htm.1) (sq_nonneg _))
        (le_of_lt (mul_pos ht0 h1t))
  have h0 := hmono (Set.left_mem_Icc.mpr (le_of_lt hyμ))
    (Set.right_mem_Icc.mpr (le_of_lt hyμ)) (le_of_lt hyμ)
  have hself : bernoulliKL y y = 0 := by
    unfold bernoulliKL
    rw [div_self (ne_of_gt hy0), div_self (by linarith)]; simp
  simp only [hself, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at h0
  linarith

-- === MODULE: M03_Part.lean ===
private lemma smalls_ratio_sum_le {μ₁ y : ℝ} (hy0 : 0 < y) (hyμ : y < μ₁) (hμ1 : μ₁ < 1) (j : ℕ) :
    ∑ s ∈ (Finset.range (j + 1)).filter (fun s : ℕ => s ≤ Nat.floor (y * (j : ℝ))),
      binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ) ≤
    μ₁ / (μ₁ - y) * Real.exp (-bernoulliKL y μ₁ * (j : ℝ)) := by
  set R := μ₁ * (1 - y) / (y * (1 - μ₁))
  set D := bernoulliKL y μ₁
  have hμ0 : 0 < μ₁ := lt_trans hy0 hyμ
  have h1y : 0 < 1 - y := by linarith
  have h1μ : 0 < 1 - μ₁ := by linarith
  have hRgt1 : 1 < R := by
    dsimp [R]; rw [one_lt_div (mul_pos hy0 h1μ)]; nlinarith
  have hRpos : 0 < R := by linarith
  have hterm : ∀ s ∈ (Finset.range (j + 1)).filter (fun s : ℕ => s ≤ Nat.floor (y * (j : ℝ))),
      binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ) ≤
      (1 / (1 - y)) * ((1 - μ₁) / (1 - y)) ^ j * R ^ s := by
    intro s hs
    have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
    have hpmf_pos : 0 < binomPMF j y s := by
      unfold binomPMF
      exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hsj) (pow_pos hy0 s))
        (pow_pos h1y (j - s))
    have hcdf_lb : (1 - y) * binomPMF j y s ≤ binomCDF (j + 1) y (s : ℝ) := by
      have h1 := binomCDF_succ_ge j (le_of_lt hy0) (le_of_lt (lt_trans hyμ hμ1)) (s : ℝ)
      have h2 : binomPMF j y s ≤ binomCDF j y (s : ℝ) := by
        unfold binomCDF
        exact Finset.single_le_sum (fun k _ => binomPMF_nonneg j (le_of_lt hy0) (by linarith) k)
          (by simp [Nat.lt_succ_iff.mpr hsj])
      exact (mul_le_mul_of_nonneg_left h2 (le_of_lt h1y)).trans h1
    have h1 := div_le_div_of_nonneg_left (binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s)
      (mul_pos h1y hpmf_pos) hcdf_lb
    refine h1.trans_eq ?_
    unfold binomPMF
    have hch : (Nat.choose j s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsj).ne'
    have hpow : (1 - μ₁) ^ j = (1 - μ₁) ^ s * (1 - μ₁) ^ (j - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hsj]
    have hpowy : (1 - y) ^ j = (1 - y) ^ s * (1 - y) ^ (j - s) := by
      rw [← pow_add, Nat.add_sub_cancel' hsj]
    dsimp [R]
    simp_rw [div_pow, mul_pow]
    rw [hpow, hpowy]
    field_simp
  have hfl_le : Nat.floor (y * (j : ℝ)) ≤ j :=
    Nat.floor_le_of_le (by nlinarith [show y ≤ 1 by linarith])
  have hfilt_eq : (Finset.range (j + 1)).filter (fun s : ℕ => s ≤ Nat.floor (y * (j : ℝ))) =
      Finset.range (Nat.floor (y * (j : ℝ)) + 1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
  calc ∑ s ∈ (Finset.range (j + 1)).filter (fun s : ℕ => s ≤ Nat.floor (y * (j : ℝ))),
        binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)
      ≤ ∑ s ∈ Finset.range (Nat.floor (y * (j : ℝ)) + 1),
        (1 / (1 - y)) * ((1 - μ₁) / (1 - y)) ^ j * R ^ s := by
        rw [hfilt_eq]; exact Finset.sum_le_sum (by rwa [← hfilt_eq])
    _ = (1 / (1 - y)) * ((1 - μ₁) / (1 - y)) ^ j *
        ((R ^ (Nat.floor (y * (j : ℝ)) + 1) - 1) / (R - 1)) := by
        rw [← Finset.mul_sum, geom_sum_eq (ne_of_gt hRgt1)]
    _ ≤ (1 / (1 - y)) * ((1 - μ₁) / (1 - y)) ^ j *
        (R / (R - 1) * (R ^ (y * (j : ℝ)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hnum : R ^ (Nat.floor (y * (j : ℝ)) + 1) - 1 ≤ R * (R ^ (y * (j : ℝ))) := by
          have h1 : R ^ (Nat.floor (y * (j : ℝ)) + 1) = R * (R ^ ((Nat.floor (y * (j : ℝ)) : ℝ))) := by
            rw [Real.rpow_natCast, pow_succ']
          have h2 : R ^ ((Nat.floor (y * (j : ℝ)) : ℝ)) ≤ R ^ (y * (j : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (le_of_lt hRgt1) (Nat.floor_le (by positivity))
          linarith [mul_le_mul_of_nonneg_left h2 (le_of_lt hRpos)]
        rw [show R / (R - 1) * (R ^ (y * (j : ℝ))) = R * (R ^ (y * (j : ℝ))) / (R - 1) by ring]
        exact div_le_div_of_nonneg_right hnum (by linarith)
    _ = μ₁ / (μ₁ - y) * Real.exp (-D * (j : ℝ)) := by
        have hcoeff : (1 / (1 - y)) * (R / (R - 1)) = μ₁ / (μ₁ - y) := by
          have hR1 : R - 1 = (μ₁ - y) / (y * (1 - μ₁)) := by
            dsimp [R]
            have hne2 : y ≠ 0 := ne_of_gt hy0
            have hne3 : 1 - μ₁ ≠ 0 := ne_of_gt h1μ
            rw [div_sub_one (mul_ne_zero hne2 hne3)]; congr 1; ring
          rw [hR1]; dsimp [R]
          have hne1 : 1 - y ≠ 0 := ne_of_gt h1y
          have hne2 : y ≠ 0 := ne_of_gt hy0
          have hne3 : 1 - μ₁ ≠ 0 := ne_of_gt h1μ
          have hne4 : μ₁ - y ≠ 0 := ne_of_gt (sub_pos.mpr hyμ)
          field_simp [hne1, hne2, hne3, hne4]
        have hexp : ((1 - μ₁) / (1 - y)) ^ j * (R ^ (y * (j : ℝ))) =
            Real.exp (-D * (j : ℝ)) := by
          have hlog1 : Real.log (((1 - μ₁) / (1 - y)) ^ j * (R ^ (y * (j : ℝ)))) =
              -D * (j : ℝ) := by
            rw [Real.log_mul (ne_of_gt (pow_pos (div_pos h1μ h1y) j))
                  (ne_of_gt (Real.rpow_pos_of_pos hRpos _)),
                Real.log_pow, Real.log_rpow hRpos]
            have hlogR : Real.log R = Real.log (μ₁ / y) + Real.log ((1 - y) / (1 - μ₁)) := by
              dsimp [R]
              rw [show μ₁ * (1 - y) / (y * (1 - μ₁)) = (μ₁ / y) * ((1 - y) / (1 - μ₁)) from mul_div_mul_comm _ _ _ _,
                  Real.log_mul (ne_of_gt (div_pos hμ0 hy0)) (ne_of_gt (div_pos h1y h1μ))]
            have hln1 : Real.log (μ₁ / y) = -Real.log (y / μ₁) := by
              rw [← Real.log_inv, inv_div]
            have hln2 : Real.log ((1 - μ₁) / (1 - y)) = -Real.log ((1 - y) / (1 - μ₁)) := by
              rw [← Real.log_inv, inv_div]
            dsimp [D, bernoulliKL]
            rw [hlogR, hln1, hln2]; ring
          rw [← Real.exp_log (mul_pos (pow_pos (div_pos h1μ h1y) j)
                (Real.rpow_pos_of_pos hRpos _)), hlog1]
        rw [← hexp, ← hcoeff]; ring

/-- Proof of Lemma 3 (piecewise upper bound on `avgGeomTruncExp`). -/
theorem aux_proof_5 : aux_stmt_5 := by
  intro T hT μ₁ y hy0 hyμ hμ1 j
  set Δ' := μ₁ - y
  set R := μ₁ * (1 - y) / (y * (1 - μ₁))
  set D := bernoulliKL y μ₁
  have hμ0 : 0 < μ₁ := lt_trans hy0 hyμ
  have hΔ' : 0 < Δ' := sub_pos.mpr hyμ
  have hy1 : y < 1 := lt_trans hyμ hμ1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have h1μ : 0 < 1 - μ₁ := sub_pos.mpr hμ1
  have hRgt1 : 1 < R := by
    dsimp [R]; rw [one_lt_div (mul_pos hy0 h1μ)]; nlinarith
  have hRpos : 0 < R := by linarith
  have hDpos : 0 < D := bernoulliKL_pos hy0 hyμ hμ1
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsmall_common : ∀ (extra : ℝ),
      (∀ s : ℕ, s ≤ j → Nat.floor (y * (j : ℝ)) < s → s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) →
        binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ) ≤ extra) →
      0 ≤ extra →
      avgGeomTruncExp j μ₁ y T ≤ 1 + extra + μ₁ / Δ' * Real.exp (-D * (j : ℝ)) := by
    intro extra hextra hnn_extra
    have hstep1 : avgGeomTruncExp j μ₁ y T ≤
        (∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) - 1 := by
      unfold avgGeomTruncExp
      calc ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s * geomTrialsTruncExp j s y T
          ≤ ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s * (1 / binomCDF (j + 1) y (s : ℝ) - 1) :=
            Finset.sum_le_sum fun s hs =>
              mul_le_mul_of_nonneg_left
                (geomTrialsTruncExp_le_inv_sub_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
                  (le_of_lt hy0) hy1 T)
                (binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s)
        _ = (∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) -
            ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
        _ = (∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) - 1 := by
            rw [binomPMF_sum_eq_one]
    have hpart : ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ) =
        (∑ s ∈ (Finset.range (j + 1)).filter (fun s => s ≤ Nat.floor (y * (j : ℝ))),
          binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) +
        (∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))),
          binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) +
        (∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s),
          binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) := by
      have h12 : ∀ s : ℕ, s ∈ (Finset.range (j + 1)) →
          (s ≤ Nat.floor (y * (j : ℝ))) ∨
          (Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))) ∨
          (Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s) := by intro s _; omega
      have ha := Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1))
        (fun s => s ≤ Nat.floor (y * (j : ℝ)))
        (fun s => binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ))
      have hb := Finset.sum_filter_add_sum_filter_not
        ((Finset.range (j + 1)).filter (fun s => ¬ s ≤ Nat.floor (y * (j : ℝ))))
        (fun s => s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)))
        (fun s => binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ))
      simp only [Finset.filter_filter] at hb
      have hf1 : (Finset.range (j + 1)).filter
          (fun s => ¬ s ≤ Nat.floor (y * (j : ℝ)) ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))) =
          (Finset.range (j + 1)).filter
          (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))) := by
        ext s; simp only [Finset.mem_filter, not_le]
      have hf2 : (Finset.range (j + 1)).filter
          (fun s => ¬ s ≤ Nat.floor (y * (j : ℝ)) ∧ ¬ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))) =
          (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s) := by
        ext s; simp only [Finset.mem_filter, not_le, not_lt]
        have hfc := Nat.floor_le_ceil (y * (j : ℝ))
        have hmono : y * (j : ℝ) ≤ y * ((j + 1 : ℕ) : ℝ) := by push_cast; nlinarith
        have hcm : Nat.ceil (y * (j : ℝ)) ≤ Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) := Nat.ceil_mono hmono
        exact and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨by
          have hlt_fc : Nat.floor (y * (j : ℝ)) < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) := by
            by_cases hj0 : j = 0
            · subst hj0; simp only [Nat.cast_zero, mul_zero, Nat.floor_zero, zero_add, Nat.cast_one, mul_one]
              exact Nat.ceil_pos.mpr hy0
            · have hltR : (Nat.floor (y * (j : ℝ)) : ℝ) < (Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) : ℝ) := by
                have hfl := Nat.floor_le (by positivity : 0 ≤ y * (j : ℝ))
                have hcl := Nat.le_ceil (y * ((j + 1 : ℕ) : ℝ))
                push_cast at hcl ⊢; linarith
              exact_mod_cast hltR
          exact lt_of_lt_of_le hlt_fc h, h⟩⟩
      rw [hf1, hf2] at hb; linarith
    have hb_small := smalls_ratio_sum_le hy0 hyμ hμ1 j
    have hb_mid : (∑ s ∈ (Finset.range (j + 1)).filter
        (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))),
        binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) ≤ extra := by
      have hcard : ((Finset.range (j + 1)).filter
          (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)))).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        simp only [Finset.mem_filter] at ha hb
        have hgap : Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ Nat.floor (y * (j : ℝ)) + 2 := by
          refine Nat.ceil_le.mpr ?_
          push_cast; linarith [Nat.lt_floor_add_one (y * (j : ℝ))]
        omega
      calc ∑ s ∈ (Finset.range (j + 1)).filter
              (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))),
              binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)
          ≤ ∑ _s ∈ (Finset.range (j + 1)).filter
              (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))), extra :=
            Finset.sum_le_sum fun s hs => by
              simp only [Finset.mem_filter, Finset.mem_range] at hs
              exact hextra s (by omega) hs.2.1 hs.2.2
        _ = (((Finset.range (j + 1)).filter
              (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)))).card : ℝ) * extra := by
            simp
        _ ≤ 1 * extra := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hnn_extra
        _ = extra := one_mul _
    have hb_large : (∑ s ∈ (Finset.range (j + 1)).filter
        (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s),
        binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) ≤ 2 := by
      calc ∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s),
            binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)
          ≤ ∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s),
            2 * binomPMF j μ₁ s := Finset.sum_le_sum fun s hs => by
              have hc : Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s := (Finset.mem_filter.mp hs).2
              have hhalf : (1 : ℝ) / 2 ≤ binomCDF (j + 1) y (s : ℝ) :=
                binomCDF_ge_half_of_ceil_le (j + 1) (le_of_lt hy0) (le_of_lt hy1)
                  (by rwa [show ((j + 1 : ℕ) : ℝ) * y = y * ((j + 1 : ℕ) : ℝ) by ring])
              rw [div_le_iff₀ (by linarith)]
              have hnn := binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s
              nlinarith
        _ = 2 * ∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s),
            binomPMF j μ₁ s := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun s _ _ => binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s) (by norm_num)
        _ = 2 := by rw [binomPMF_sum_eq_one, mul_one]
    linarith
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1
    intro _
    refine hsmall_common (2 / (1 - y)) ?_ (by positivity)
    intro s hsj hfl _
    have hceil_le : Nat.ceil ((j : ℝ) * y) ≤ s := by
      have h2 : Nat.ceil (y * (j : ℝ)) ≤ Nat.floor (y * (j : ℝ)) + 1 := by
        refine Nat.ceil_le.mpr ?_; push_cast; linarith [Nat.lt_floor_add_one (y * (j : ℝ))]
      rw [mul_comm]; omega
    have hhalf := binomCDF_ge_half_of_ceil_le j (le_of_lt hy0) (le_of_lt hy1) hceil_le
    have hlb : (1 - y) / 2 ≤ binomCDF (j + 1) y (s : ℝ) := by
      have := binomCDF_succ_ge j (le_of_lt hy0) (le_of_lt hy1) (s : ℝ)
      nlinarith
    have hpmf_le1 : binomPMF j μ₁ s ≤ 1 := by
      calc binomPMF j μ₁ s
          ≤ ∑ k ∈ Finset.range (j + 1), binomPMF j μ₁ k :=
            Finset.single_le_sum (fun k _ => binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) k)
              (Finset.mem_range.mpr (Nat.lt_succ_of_le hsj))
        _ = 1 := binomPMF_sum_eq_one j μ₁
    calc binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)
        ≤ 1 / ((1 - y) / 2) := div_le_div₀ (by norm_num) hpmf_le1 (by positivity) hlb
      _ = 2 / (1 - y) := by field_simp
  · -- Branch 2
    intro _ _
    refine hsmall_common (R ^ y / (1 - y) * Real.exp (-D * (j : ℝ))) ?_ (by positivity)
    intro s hsj _ hlt
    have hs_ub : (s : ℝ) ≤ y * (j : ℝ) + y := by
      have h1 : s ≤ Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) - 1 := by omega
      have h2 : ((s : ℝ)) < y * ((j + 1 : ℕ) : ℝ) := by
        by_contra hc; push_neg at hc
        have : Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s := Nat.ceil_le.mpr hc
        omega
      have h3 : (s : ℝ) ≤ y * (j : ℝ) + y := by
        have : y * ((j + 1 : ℕ) : ℝ) = y * (j : ℝ) + y := by push_cast; ring
        linarith
      exact h3
    have hpmf_pos : 0 < binomPMF j y s := by
      unfold binomPMF
      exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hsj) (pow_pos hy0 s))
        (pow_pos h1y (j - s))
    have hcdf_lb : (1 - y) * binomPMF j y s ≤ binomCDF (j + 1) y (s : ℝ) := by
      have h1 := binomCDF_succ_ge j (le_of_lt hy0) (le_of_lt hy1) (s : ℝ)
      have h2 : binomPMF j y s ≤ binomCDF j y (s : ℝ) := by
        unfold binomCDF
        exact Finset.single_le_sum (fun k _ => binomPMF_nonneg j (le_of_lt hy0) (le_of_lt hy1) k)
          (by simp [Nat.lt_succ_iff.mpr hsj])
      exact (mul_le_mul_of_nonneg_left h2 (le_of_lt h1y)).trans h1
    have h1 := div_le_div_of_nonneg_left (binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s)
      (mul_pos h1y hpmf_pos) hcdf_lb
    refine h1.trans ?_
    have hrat : binomPMF j μ₁ s / ((1 - y) * binomPMF j y s) =
        (1 / (1 - y)) * ((1 - μ₁) / (1 - y)) ^ j * R ^ s := by
      unfold binomPMF
      have hch : (Nat.choose j s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hsj).ne'
      have hpow : (1 - μ₁) ^ j = (1 - μ₁) ^ s * (1 - μ₁) ^ (j - s) := by
        rw [← pow_add, Nat.add_sub_cancel' hsj]
      have hpowy : (1 - y) ^ j = (1 - y) ^ s * (1 - y) ^ (j - s) := by
        rw [← pow_add, Nat.add_sub_cancel' hsj]
      dsimp [R]; rw [div_pow, div_pow, mul_pow, mul_pow, hpow, hpowy]; field_simp
    rw [hrat]
    have hRle : R ^ s ≤ R ^ (y * (j : ℝ) + y) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (le_of_lt hRgt1) hs_ub
    calc (1 / (1 - y)) * ((1 - μ₁) / (1 - y)) ^ j * R ^ s
        ≤ (1 / (1 - y)) * ((1 - μ₁) / (1 - y)) ^ j * R ^ (y * (j : ℝ) + y) :=
          mul_le_mul_of_nonneg_left hRle (by positivity)
      _ = R ^ y / (1 - y) * Real.exp (-D * (j : ℝ)) := by
          rw [Real.rpow_add hRpos]
          have hexp : ((1 - μ₁) / (1 - y)) ^ j * R ^ (y * (j : ℝ)) =
              Real.exp (-D * (j : ℝ)) := by
            have hlog1 : Real.log (((1 - μ₁) / (1 - y)) ^ j * R ^ (y * (j : ℝ))) =
                -D * (j : ℝ) := by
              rw [Real.log_mul (ne_of_gt (pow_pos (div_pos h1μ h1y) j))
                    (ne_of_gt (Real.rpow_pos_of_pos hRpos _)),
                  Real.log_pow, Real.log_rpow hRpos]
              have hlogR : Real.log R = Real.log (μ₁ / y) + Real.log ((1 - y) / (1 - μ₁)) := by
                dsimp [R]
                rw [show μ₁ * (1 - y) / (y * (1 - μ₁)) = (μ₁ / y) * ((1 - y) / (1 - μ₁)) from mul_div_mul_comm _ _ _ _,
                    Real.log_mul (ne_of_gt (div_pos hμ0 hy0)) (ne_of_gt (div_pos h1y h1μ))]
              have hln1 : Real.log (μ₁ / y) = -Real.log (y / μ₁) := by
                rw [← Real.log_inv, inv_div]
              have hln2 : Real.log ((1 - μ₁) / (1 - y)) = -Real.log ((1 - y) / (1 - μ₁)) := by
                rw [← Real.log_inv, inv_div]
              dsimp [D, bernoulliKL]; rw [hlogR, hln1, hln2]; ring
            rw [← Real.exp_log (mul_pos (pow_pos (div_pos h1μ h1y) j)
                  (Real.rpow_pos_of_pos hRpos _)), hlog1]
          calc (1 / (1 - y)) * ((1 - μ₁) / (1 - y)) ^ j *
                (R ^ (y * (j : ℝ)) * R ^ y)
              = R ^ y / (1 - y) * (((1 - μ₁) / (1 - y)) ^ j *
                  R ^ (y * (j : ℝ))) := by ring
            _ = R ^ y / (1 - y) * Real.exp (-D * (j : ℝ)) := by rw [hexp]
  · -- Branch 3: j >= 4 ln T / Δ'^2
    intro hj
    by_cases hT4 : T ≤ 4
    · have h1 : avgGeomTruncExp j μ₁ y T ≤ (T : ℝ) := by
        unfold avgGeomTruncExp
        calc ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s * geomTrialsTruncExp j s y T
            ≤ ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s * (T : ℝ) :=
              Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
                (geomTrialsTruncExp_le_T j s y T) (binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s)
          _ = (T : ℝ) := by rw [← Finset.sum_mul, binomPMF_sum_eq_one, one_mul]
      have h2 : (T : ℝ) ≤ 16 / (T : ℝ) := by
        rw [le_div_iff₀ hTpos]
        have : T * T ≤ 16 := by nlinarith
        exact_mod_cast this
      linarith
    have hT5 : (5 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show 5 ≤ T by omega)
    have h8T : 8 / (T : ℝ) ^ 2 ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have he2 : Real.exp (2 * Δ') ≤ 8 := by
      have h1 : 2 * Δ' ≤ 2 := by linarith
      have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      calc Real.exp (2 * Δ') ≤ Real.exp 2 := Real.exp_le_exp.mpr h1
        _ = Real.exp 1 * Real.exp 1 := h2
        _ ≤ 2.72 * 2.72 := mul_le_mul he he (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ ≤ 8 := by norm_num
    have hexp_j : Real.exp (-2 * (j : ℝ) * (Δ' / 2) ^ 2) ≤ 1 / (T : ℝ) ^ 2 := by
      have harg : -2 * (j : ℝ) * (Δ' / 2) ^ 2 ≤ -2 * Real.log (T : ℝ) := by
        have h' : 4 * Real.log (T : ℝ) ≤ (j : ℝ) * Δ' ^ 2 := (div_le_iff₀ (by positivity)).mp hj
        nlinarith
      calc Real.exp (-2 * (j : ℝ) * (Δ' / 2) ^ 2)
          ≤ Real.exp (-2 * Real.log (T : ℝ)) := Real.exp_le_exp.mpr harg
        _ = 1 / (T : ℝ) ^ 2 := by
            rw [show -2 * Real.log (T : ℝ) = -(2 * Real.log (T : ℝ)) by ring, Real.exp_neg,
                show 2 * Real.log (T : ℝ) = Real.log ((T : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
                Real.exp_log (by positivity), one_div]
    set thr := (y + Δ' / 2) * (j : ℝ)
    have hbad_prob : binomCDF j μ₁ thr ≤ 1 / (T : ℝ) ^ 2 := by
      have h := (aux_proof_8 j μ₁ (Δ' / 2) (le_of_lt hμ0) (le_of_lt hμ1) (by positivity)).1
      have heq : (j : ℝ) * μ₁ - (j : ℝ) * (Δ' / 2) = thr := by dsimp [thr, Δ']; ring
      rw [heq] at h; exact h.trans hexp_j
    have hgood_bound : ∀ s : ℕ, s ≤ j → thr ≤ (s : ℝ) →
        geomTrialsTruncExp j s y T ≤ 1 / (1 - 8 / (T : ℝ) ^ 2) - 1 := by
      intro s hsj hs
      have h := (aux_proof_8 j y (Δ' / 2) (le_of_lt hy0) (le_of_lt hy1) (by positivity)).2.2
      have hcdf_mono : binomCDF (j + 1) y ((j : ℝ) * y + (j : ℝ) * (Δ' / 2)) ≤
          binomCDF (j + 1) y (s : ℝ) :=
        binomCDF_mono_x (j + 1) (le_of_lt hy0) (le_of_lt hy1) (by dsimp [thr] at hs; linarith)
      have htail_le : 1 - binomCDF (j + 1) y (s : ℝ) ≤ 8 / (T : ℝ) ^ 2 := by
        have h1 : Real.exp (4 * (Δ' / 2)) / Real.exp (2 * (j : ℝ) * (Δ' / 2) ^ 2) =
            Real.exp (2 * Δ') * Real.exp (-2 * (j : ℝ) * (Δ' / 2) ^ 2) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2 <;> ring
        rw [h1] at h
        calc 1 - binomCDF (j + 1) y (s : ℝ)
            ≤ 1 - binomCDF (j + 1) y ((j : ℝ) * y + (j : ℝ) * (Δ' / 2)) := by linarith
          _ ≤ Real.exp (2 * Δ') * Real.exp (-2 * (j : ℝ) * (Δ' / 2) ^ 2) := h
          _ ≤ 8 * (1 / (T : ℝ) ^ 2) := mul_le_mul he2 hexp_j (le_of_lt (Real.exp_pos _)) (by norm_num)
          _ = 8 / (T : ℝ) ^ 2 := by ring
      have hlb : 1 - 8 / (T : ℝ) ^ 2 ≤ binomCDF (j + 1) y (s : ℝ) := by linarith
      exact (geomTrialsTruncExp_le_inv_sub_one hsj (le_of_lt hy0) hy1 T).trans
        (sub_le_sub_right (div_le_div_of_nonneg_left zero_le_one (by linarith) hlb) 1)
    unfold avgGeomTruncExp
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1))
      (fun s : ℕ => (s : ℝ) ≤ thr)
      (fun s => binomPMF j μ₁ s * geomTrialsTruncExp j s y T)).symm
    rw [hsplit]
    have hpart1 : (∑ s ∈ (Finset.range (j + 1)).filter (fun s : ℕ => (s : ℝ) ≤ thr),
        binomPMF j μ₁ s * geomTrialsTruncExp j s y T) ≤ 1 / (T : ℝ) := by
      calc _ ≤ ∑ s ∈ (Finset.range (j + 1)).filter (fun s : ℕ => (s : ℝ) ≤ thr),
              binomPMF j μ₁ s * (T : ℝ) := Finset.sum_le_sum fun s _ =>
                mul_le_mul_of_nonneg_left (geomTrialsTruncExp_le_T j s y T)
                  (binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s)
        _ = binomCDF j μ₁ thr * (T : ℝ) := by rw [← Finset.sum_mul]; rfl
        _ ≤ (1 / (T : ℝ) ^ 2) * (T : ℝ) := mul_le_mul_of_nonneg_right hbad_prob (le_of_lt hTpos)
        _ = 1 / (T : ℝ) := by field_simp
    have hpart2 : (∑ s ∈ (Finset.range (j + 1)).filter (fun s : ℕ => ¬ (s : ℝ) ≤ thr),
        binomPMF j μ₁ s * geomTrialsTruncExp j s y T) ≤ 16 / (T : ℝ) ^ 2 := by
      have hfrac : 1 / (1 - 8 / (T : ℝ) ^ 2) - 1 ≤ 16 / (T : ℝ) ^ 2 := by
        have hpos : 0 < 1 - 8 / (T : ℝ) ^ 2 := by linarith
        have hne : 1 - 8 / (T : ℝ) ^ 2 ≠ 0 := ne_of_gt hpos
        rw [show 1 / (1 - 8 / (T : ℝ) ^ 2) - 1 = (8 / (T : ℝ) ^ 2) / (1 - 8 / (T : ℝ) ^ 2) by
          rw [div_sub_one hne]; ring]
        rw [div_le_iff₀ hpos, show 16 / (T : ℝ) ^ 2 * (1 - 8 / (T : ℝ) ^ 2) =
            (16 * (1 - 8 / (T : ℝ) ^ 2)) / (T : ℝ) ^ 2 by ring]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc _ ≤ ∑ s ∈ (Finset.range (j + 1)).filter (fun s : ℕ => ¬ (s : ℝ) ≤ thr),
              binomPMF j μ₁ s * (16 / (T : ℝ) ^ 2) := Finset.sum_le_sum fun s hs => by
                simp only [Finset.mem_filter, Finset.mem_range] at hs
                exact mul_le_mul_of_nonneg_left
                  ((hgood_bound s (by omega) (le_of_not_ge hs.2)).trans hfrac)
                  (binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s)
        _ = (∑ s ∈ (Finset.range (j + 1)).filter (fun s : ℕ => ¬ (s : ℝ) ≤ thr),
              binomPMF j μ₁ s) * (16 / (T : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (16 / (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_right
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun s _ _ => binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s).trans_eq
                (binomPMF_sum_eq_one j μ₁)) (by positivity)
        _ = 16 / (T : ℝ) ^ 2 := one_mul _
    have h16 : 16 / (T : ℝ) ^ 2 ≤ 15 / (T : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hTpos]; nlinarith
    have hsum16 : 1 / (T : ℝ) + 15 / (T : ℝ) = 16 / (T : ℝ) := by ring
    linarith

-- =========================================================================
-- Part 5: Thompson Sampling measurability, tape independence, Lemmas 2, 4, 5
-- =========================================================================

instance isProb_rewardTape (N M : ℕ) (μ : Fin N → unitInterval) :
    IsProbabilityMeasure (rewardTapeMeasure N M μ) := by
  unfold rewardTapeMeasure; infer_instance

instance isProb_betaTape (N T : ℕ) :
    IsProbabilityMeasure (betaTapeMeasure N T) := by
  unfold betaTapeMeasure
  haveI : ∀ s f : Fin (T + 1), IsProbabilityMeasure (betaMeasure ((s.val : ℝ) + 1) ((f.val : ℝ) + 1)) :=
    fun s f => isProbabilityMeasureBeta (by positivity) (by positivity)
  infer_instance

instance isProb_tsMeasure (N T M : ℕ) (μ : Fin N → unitInterval) :
    IsProbabilityMeasure (tsMeasure N T M μ) := by
  unfold tsMeasure; infer_instance

private lemma argmaxFin_le {N : ℕ} (hN : 0 < N) (θ : Fin N → ℝ) (i : Fin N) :
    θ i ≤ θ (argmaxFin hN θ) := by
  unfold argmaxFin
  have h : ∀ (k : ℕ) (hk : k ≤ N),
      ∀ (j : Fin N), j.val < k →
        θ j ≤ θ (Fin.foldl k (fun best r =>
          if θ best < θ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ then
            ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ else best) ⟨0, hN⟩) := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      rw [Fin.foldl_succ_last]
      by_cases hjk : j.val < k
      · have hprev := ih (by omega) j hjk
        split_ifs with hcmp
        · exact hprev.trans (le_of_lt hcmp)
        · exact hprev
      · have hjeq : j = ⟨k, by have := j.isLt; omega⟩ :=
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp hj) (Nat.le_of_not_lt hjk))
        have hval : θ j = θ ⟨k, by omega⟩ := congrArg θ hjeq
        rw [hval]
        split_ifs with hcmp
        · exact le_rfl
        · exact not_lt.mp hcmp
  exact h N le_rfl i i.isLt

private lemma measurable_comp_fin {N : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (f : Fin N → α → β) (hf : ∀ i, Measurable (f i)) (g : α → Fin N) (hg : Measurable g) :
    Measurable (fun a => f (g a) a) := by
  intro s hs
  have heq : (fun a => f (g a) a) ⁻¹' s = ⋃ i : Fin N, (g ⁻¹' {i}) ∩ (f i ⁻¹' s) := by
    ext a; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun h => ⟨g a, rfl, h⟩, fun ⟨i, hi, hf'⟩ => hi ▸ hf'⟩
  rw [heq]
  exact MeasurableSet.iUnion fun i => (hg (measurableSet_singleton i)).inter (hf i hs)

private lemma measurable_argmaxFin_clean {N : ℕ} (hN : 0 < N) {α : Type*} [MeasurableSpace α]
    (θ : Fin N → α → ℝ) (hθ : ∀ i, Measurable (θ i)) :
    Measurable (fun a => argmaxFin hN (fun i => θ i a)) := by
  unfold argmaxFin
  have h : ∀ (k : ℕ) (hk : k ≤ N),
      Measurable (fun a => Fin.foldl k (fun best r =>
        if θ best a < θ ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ a then
          ⟨r.val, lt_of_lt_of_le r.isLt hk⟩ else best) ⟨0, hN⟩) := by
    intro k
    induction k with
    | zero => intro _; exact measurable_const
    | succ k ih =>
      intro hk
      simp_rw [Fin.foldl_succ_last]
      have hprev := ih (by omega)
      set idx : Fin N := ⟨k, by omega⟩
      have hm1 := measurable_comp_fin θ hθ _ hprev
      exact Measurable.ite (measurableSet_lt hm1 (hθ idx)) measurable_const hprev
  exact h N le_rfl

private lemma tsStateAt_sum_eq {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (t : ℕ) (ht : t ≤ T) :
    ∑ i : Fin N, tsPlaysAt hN hM ω i t = t := by
  induction t with
  | zero => simp [tsPlaysAt, tsSuccAt, tsFailAt, tsStateAt]
  | succ t ih =>
    have htlt : t < T := by omega
    have hprev := ih (by omega)
    unfold tsPlaysAt tsSuccAt tsFailAt tsStateAt
    rw [dif_pos htlt]
    unfold tsStep
    set st := tsStateAt hN hM ω t
    set i := tsChoose hN ω ⟨t, htlt⟩ st
    have hbranch : ∀ b : Bool,
        ∑ j : Fin N, ((if b then (Function.update st.1 i (st.1 i + 1), st.2)
          else (st.1, Function.update st.2 i (st.2 i + 1))).1 j +
         (if b then (Function.update st.1 i (st.1 i + 1), st.2)
          else (st.1, Function.update st.2 i (st.2 i + 1))).2 j) =
        (∑ j : Fin N, (st.1 j + st.2 j)) + 1 := fun b => by
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_update_of_mem (Finset.mem_univ i),
            Finset.sdiff_singleton_eq_erase]
        have h1 := Finset.add_sum_erase Finset.univ st.2 (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ st.1 (Finset.mem_univ i)
        omega
      · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_update_of_mem (Finset.mem_univ i),
            Finset.sdiff_singleton_eq_erase]
        have h1 := Finset.add_sum_erase Finset.univ st.1 (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ st.2 (Finset.mem_univ i)
        omega
    exact (hbranch _).trans (by rw [show (∑ j : Fin N, (st.1 j + st.2 j)) = t from hprev])

private lemma tsPlaysAt_le {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) (t : ℕ) (ht : t ≤ T) : tsPlaysAt hN hM ω i t ≤ t := by
  calc tsPlaysAt hN hM ω i t
      ≤ ∑ j : Fin N, tsPlaysAt hN hM ω j t :=
        Finset.single_le_sum (f := fun j => tsPlaysAt hN hM ω j t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = t := tsStateAt_sum_eq hN hM ω t ht

private lemma tsPlaysAt_step {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) (t : Fin T) :
    tsPlaysAt hN hM ω i (t.val + 1) =
      tsPlaysAt hN hM ω i t.val + if tsArmAt hN hM ω t = i then 1 else 0 := by
  unfold tsPlaysAt tsSuccAt tsFailAt
  conv_lhs => unfold tsStateAt
  rw [dif_pos t.isLt]
  unfold tsStep tsArmAt
  set st := tsStateAt hN hM ω t.val
  set j := tsChoose hN ω t st
  by_cases hji : j = i
  · subst hji
    have hidx : min (st.1 j + st.2 j) (M - 1) < M := by have := t.isLt; omega
    rw [show (if tsChoose hN ω t st = j then 1 else 0) = 1 from if_pos rfl]
    by_cases hval : ω.1 j ⟨min (st.1 j + st.2 j) (M - 1), hidx⟩ = true
    · rw [if_pos hval]; dsimp only; rw [Function.update_self]; exact Nat.add_right_comm _ _ _
    · rw [if_neg hval]; dsimp only; rw [Function.update_self]; exact Nat.add_assoc _ _ _ |>.symm
  · have hidx : min (st.1 j + st.2 j) (M - 1) < M := by have := t.isLt; omega
    rw [show (if tsChoose hN ω t st = i then 1 else 0) = 0 from if_neg hji, add_zero]
    by_cases hval : ω.1 j ⟨min (st.1 j + st.2 j) (M - 1), hidx⟩ = true
    · rw [if_pos hval]; dsimp only; rw [Function.update_of_ne (Ne.symm hji)]
    · rw [if_neg hval]; dsimp only; rw [Function.update_of_ne (Ne.symm hji)]

private lemma tsPlaysAt_mono {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    tsPlaysAt hN hM ω i t₁ ≤ tsPlaysAt hN hM ω i t₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm : m < T
    · have hs := tsPlaysAt_step hN hM ω i ⟨m, hm⟩
      refine ih.trans ?_
      rw [hs]; split_ifs <;> exact Nat.le_add_right _ _
    · have heq : tsStateAt hN hM ω (m + 1) = tsStateAt hN hM ω m := by
        conv_lhs => unfold tsStateAt
        rw [dif_neg hm]
      simp only [tsPlaysAt, tsSuccAt, tsFailAt, heq]
      exact ih

private lemma tsPlaysAt_T_eq_card {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) :
    tsPlaysAt hN hM ω i T =
      ((Finset.univ : Finset (Fin T)).filter (fun t => tsArmAt hN hM ω t = i)).card := by
  have h : ∀ k : ℕ, k ≤ T → tsPlaysAt hN hM ω i k =
      ((Finset.univ : Finset (Fin T)).filter (fun t => t.val < k ∧ tsArmAt hN hM ω t = i)).card := by
    intro k
    induction k with
    | zero => intro _; simp [tsPlaysAt, tsSuccAt, tsFailAt, tsStateAt]
    | succ k ih =>
      intro hk
      rw [tsPlaysAt_step hN hM ω i ⟨k, by omega⟩, ih (by omega)]
      by_cases ha : tsArmAt hN hM ω ⟨k, by omega⟩ = i
      · rw [if_pos ha]
        have hf : (Finset.univ : Finset (Fin T)).filter (fun t => t.val < k + 1 ∧ tsArmAt hN hM ω t = i) =
            insert ⟨k, by omega⟩
              ((Finset.univ : Finset (Fin T)).filter (fun t => t.val < k ∧ tsArmAt hN hM ω t = i)) := by
          ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          constructor
          · intro ⟨ht, hi⟩
            by_cases he : t.val = k
            · left; exact he
            · right; exact ⟨by omega, hi⟩
          · rintro (htk | ⟨ht, hi⟩)
            · have : t = ⟨k, by omega⟩ := Fin.ext htk
              rw [this]; exact ⟨Nat.lt_succ_self _, by simpa [Fin.ext_iff] using ha⟩
            · exact ⟨Nat.lt_succ_of_lt ht, hi⟩
        rw [hf, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg ha, add_zero]
        congr 1; ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨ht, hi⟩
          refine ⟨?_, hi⟩
          by_contra hc
          have heq : t = ⟨k, by omega⟩ := Fin.ext (by omega)
          exact ha (heq ▸ hi)
        · intro ⟨ht, hi⟩; exact ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) (by
            intro he; exact ha ((Fin.ext he : t = ⟨k, by omega⟩) ▸ hi)), hi⟩
  have := h T le_rfl
  convert this using 2; ext t; simp [t.isLt]

private lemma tsSuccAt_eq_tape_sum {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (ω : tsSpace N T M)
    (i : Fin N) (t : ℕ) (ht : t ≤ T) :
    tsSuccAt hN hM ω i t =
      ∑ m ∈ Finset.range (tsPlaysAt hN hM ω i t),
        if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0 := by
  induction t with
  | zero => simp [tsSuccAt, tsPlaysAt, tsFailAt, tsStateAt]
  | succ t ih =>
    have htlt : t < T := by omega
    have hprev := ih (by omega)
    have hpl := tsPlaysAt_le hN hM ω i t (by omega)
    have hstep_p := tsPlaysAt_step hN hM ω i ⟨t, htlt⟩
    have hstep_eq : tsSuccAt hN hM ω i (t + 1) =
        (tsStep hN hM ω ⟨t, htlt⟩ (tsStateAt hN hM ω t)).1 i := by
      unfold tsSuccAt; conv_lhs => unfold tsStateAt
      rw [dif_pos htlt]
    rw [hstep_eq]; unfold tsStep
    by_cases ha : tsArmAt hN hM ω ⟨t, htlt⟩ = i
    · have hch : tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t) = i := ha
      rw [if_pos ha] at hstep_p
      have hidx_eq : min (tsSuccAt hN hM ω i t + tsFailAt hN hM ω i t) (M - 1) =
          tsPlaysAt hN hM ω i t := by
        have hpl' : tsSuccAt hN hM ω i t + tsFailAt hN hM ω i t ≤ t := hpl
        exact Nat.min_eq_left (by omega)
      have hp_lt_M : tsPlaysAt hN hM ω i t < M := by omega
      simp only [hch]
      cases hval : ω.1 i ⟨min ((tsStateAt hN hM ω t).1 i + (tsStateAt hN hM ω t).2 i) (M - 1), by omega⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        change tsSuccAt hN hM ω i t = _
        rw [hprev, hstep_p, Finset.sum_range_succ, dif_pos hp_lt_M]
        have hb' : ω.1 i ⟨tsPlaysAt hN hM ω i t, hp_lt_M⟩ = false := by
          rw [← hval]; exact congrArg (ω.1 i) (Fin.ext hidx_eq.symm)
        rw [hb', if_neg (by decide), add_zero]
      · simp only [↓reduceIte, Function.update_self]
        change tsSuccAt hN hM ω i t + 1 = _
        rw [hprev, hstep_p, Finset.sum_range_succ, dif_pos hp_lt_M]
        have hb' : ω.1 i ⟨tsPlaysAt hN hM ω i t, hp_lt_M⟩ = true := by
          rw [← hval]; exact congrArg (ω.1 i) (Fin.ext hidx_eq.symm)
        rw [hb', if_pos rfl]
    · have hch : tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t) ≠ i := ha
      rw [if_neg ha, add_zero] at hstep_p
      have hbody : (if ω.1 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t))
            ⟨min ((tsStateAt hN hM ω t).1 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t)) +
                  (tsStateAt hN hM ω t).2 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t))) (M - 1), by omega⟩
          then (Function.update (tsStateAt hN hM ω t).1 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t))
                  ((tsStateAt hN hM ω t).1 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t)) + 1),
                (tsStateAt hN hM ω t).2)
          else ((tsStateAt hN hM ω t).1,
                Function.update (tsStateAt hN hM ω t).2 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t))
                  ((tsStateAt hN hM ω t).2 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t)) + 1))).1 i =
          tsSuccAt hN hM ω i t := by
        cases ω.1 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t))
            ⟨min ((tsStateAt hN hM ω t).1 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t)) +
                  (tsStateAt hN hM ω t).2 (tsChoose hN ω ⟨t, htlt⟩ (tsStateAt hN hM ω t))) (M - 1), by omega⟩ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne (Ne.symm hch)] <;> rfl
      rw [hbody, hprev, hstep_p]

-- Dependency of tsStateAt on initial segment of beta tape
private lemma tsStateAt_congr_beta {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M)
    {ω ω' : tsSpace N T M} (hz : ω.1 = ω'.1) (k : ℕ)
    (hu : ∀ t : Fin T, t.val < k → ω.2 t = ω'.2 t) :
    tsStateAt hN hM ω k = tsStateAt hN hM ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold tsStateAt
    by_cases hk : k < T
    · rw [dif_pos hk, dif_pos hk]
      have hst := ih (fun t ht => hu t (by omega))
      rw [hst]
      unfold tsStep
      have hch : tsChoose hN ω ⟨k, hk⟩ (tsStateAt hN hM ω' k) =
          tsChoose hN ω' ⟨k, hk⟩ (tsStateAt hN hM ω' k) := by
        unfold tsChoose; rw [hu ⟨k, hk⟩ (Nat.lt_succ_self k)]
      simp only [hch, hz]
    · rw [dif_neg hk, dif_neg hk, ih (fun t ht => hu t (by omega))]

-- === MODULE: M04_Part.lean ===
-- Measurability of tsStateAt and derived quantities
private lemma measurable_tsSuccFail {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (k : ℕ) :
    (∀ i : Fin N, Measurable (fun ω : tsSpace N T M => tsSuccAt hN hM ω i k)) ∧
    (∀ i : Fin N, Measurable (fun ω : tsSpace N T M => tsFailAt hN hM ω i k)) := by
  induction k with
  | zero => exact ⟨fun _ => measurable_const, fun _ => measurable_const⟩
  | succ k ih =>
    by_cases hk : k < T
    · have hS := ih.1; have hF := ih.2
      have hθ : ∀ i : Fin N, Measurable (fun ω : tsSpace N T M => tsThetaAt hN hM ω i ⟨k, hk⟩) := by
        intro i
        unfold tsThetaAt
        have hp : Measurable (fun ω : tsSpace N T M =>
            ((⟨min (tsSuccAt hN hM ω i k) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)),
             (⟨min (tsFailAt hN hM ω i k) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)))) := by
          refine Measurable.prodMk ?_ ?_
          · exact (measurable_from_top (f := fun n : ℕ => (⟨min n T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)))).comp (hS i)
          · exact (measurable_from_top (f := fun n : ℕ => (⟨min n T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)))).comp (hF i)
        intro s hs
        have heq : (fun ω : tsSpace N T M =>
            let st := tsStateAt hN hM ω k
            ω.2 ⟨k, hk⟩ i ⟨min (st.1 i) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
              ⟨min (st.2 i) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) ⁻¹' s =
            ⋃ sf : Fin (T + 1) × Fin (T + 1),
              ((fun ω : tsSpace N T M =>
                ((⟨min (tsSuccAt hN hM ω i k) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)),
                 (⟨min (tsFailAt hN hM ω i k) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)))) ⁻¹' {sf}) ∩
              ((fun ω : tsSpace N T M => ω.2 ⟨k, hk⟩ i sf.1 sf.2) ⁻¹' s) := by
          ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
          exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨sf, hsf, h⟩ => by
            have h1 : sf.1 = ⟨min ((tsStateAt hN hM ω k).1 i) T, _⟩ := (Prod.mk.inj hsf).1.symm
            have h2 : sf.2 = ⟨min ((tsStateAt hN hM ω k).2 i) T, _⟩ := (Prod.mk.inj hsf).2.symm
            rw [← h1, ← h2]; exact h⟩
        rw [heq]
        refine MeasurableSet.iUnion fun sf => (hp (measurableSet_singleton sf)).inter ?_
        have hproj : Measurable (fun ω : tsSpace N T M => ω.2 ⟨k, hk⟩ i sf.1 sf.2) :=
          (measurable_pi_apply sf.2).comp ((measurable_pi_apply sf.1).comp
            ((measurable_pi_apply i).comp ((measurable_pi_apply (⟨k, hk⟩ : Fin T)).comp measurable_snd)))
        exact hproj hs
      have hch : Measurable (fun ω : tsSpace N T M => tsArmAt hN hM ω ⟨k, hk⟩) :=
        measurable_argmaxFin_clean hN _ hθ
      have hrew : Measurable (fun ω : tsSpace N T M =>
          ω.1 (tsArmAt hN hM ω ⟨k, hk⟩)
            ⟨min (tsSuccAt hN hM ω (tsArmAt hN hM ω ⟨k, hk⟩) k +
                  tsFailAt hN hM ω (tsArmAt hN hM ω ⟨k, hk⟩) k) (M - 1), by omega⟩) := by
        refine measurable_comp_fin (fun i ω => ω.1 i ⟨min (tsSuccAt hN hM ω i k + tsFailAt hN hM ω i k) (M - 1), by omega⟩) ?_ _ hch
        intro i
        have hidx : Measurable (fun ω : tsSpace N T M =>
            (⟨min (tsSuccAt hN hM ω i k + tsFailAt hN hM ω i k) (M - 1), by omega⟩ : Fin M)) :=
          (measurable_from_top (f := fun n : ℕ => (⟨min n (M - 1), by omega⟩ : Fin M))).comp ((hS i).add (hF i))
        exact measurable_comp_fin (fun m ω => ω.1 i m)
          (fun m => (measurable_pi_apply m).comp ((measurable_pi_apply i).comp measurable_fst)) _ hidx
      constructor
      · intro i
        have heq : (fun ω : tsSpace N T M => tsSuccAt hN hM ω i (k + 1)) =
            fun ω => if tsArmAt hN hM ω ⟨k, hk⟩ = i ∧
              ω.1 (tsArmAt hN hM ω ⟨k, hk⟩)
                ⟨min (tsSuccAt hN hM ω (tsArmAt hN hM ω ⟨k, hk⟩) k +
                      tsFailAt hN hM ω (tsArmAt hN hM ω ⟨k, hk⟩) k) (M - 1), by omega⟩ = true
              then tsSuccAt hN hM ω i k + 1 else tsSuccAt hN hM ω i k := by
          ext ω
          have hst : tsStateAt hN hM ω (k + 1) = tsStep hN hM ω ⟨k, hk⟩ (tsStateAt hN hM ω k) := by
            conv_lhs => unfold tsStateAt
            rw [dif_pos hk]
          simp only [tsSuccAt, tsFailAt, hst, tsStep, tsArmAt]
          set j := tsChoose hN ω ⟨k, hk⟩ (tsStateAt hN hM ω k)
          have hidx : min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1) < M := by
            have := Nat.min_le_right ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1); omega
          by_cases hji : j = i
          · subst hji
            by_cases hval : ω.1 j ⟨min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1), hidx⟩ = true
            · simp only [tsSuccAt, tsFailAt, j, hval, true_and, and_true, ↓reduceIte, Function.update_self]
            · have hvalf : ω.1 j ⟨min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1), hidx⟩ = false :=
                Bool.eq_false_iff.mpr hval
              simp only [tsSuccAt, tsFailAt, j, hvalf, Bool.false_eq_true, true_and, and_false, ↓reduceIte]
          · by_cases hval : ω.1 j ⟨min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1), hidx⟩ = true
            · simp only [j, hji, hval, false_and, ↓reduceIte, Function.update_of_ne (Ne.symm hji)]
            · have hvalf : ω.1 j ⟨min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1), hidx⟩ = false :=
                Bool.eq_false_iff.mpr hval
              simp only [j, hji, hvalf, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [heq]
        exact Measurable.ite ((hch (measurableSet_singleton i)).inter (hrew (measurableSet_singleton true)))
          ((hS i).add measurable_const) (hS i)
      · intro i
        have heq : (fun ω : tsSpace N T M => tsFailAt hN hM ω i (k + 1)) =
            fun ω => if tsArmAt hN hM ω ⟨k, hk⟩ = i ∧
              ω.1 (tsArmAt hN hM ω ⟨k, hk⟩)
                ⟨min (tsSuccAt hN hM ω (tsArmAt hN hM ω ⟨k, hk⟩) k +
                      tsFailAt hN hM ω (tsArmAt hN hM ω ⟨k, hk⟩) k) (M - 1), by omega⟩ = false
              then tsFailAt hN hM ω i k + 1 else tsFailAt hN hM ω i k := by
          ext ω
          have hst : tsStateAt hN hM ω (k + 1) = tsStep hN hM ω ⟨k, hk⟩ (tsStateAt hN hM ω k) := by
            conv_lhs => unfold tsStateAt
            rw [dif_pos hk]
          simp only [tsSuccAt, tsFailAt, hst, tsStep, tsArmAt]
          set j := tsChoose hN ω ⟨k, hk⟩ (tsStateAt hN hM ω k)
          have hidx : min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1) < M := by
            have := Nat.min_le_right ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1); omega
          by_cases hji : j = i
          · subst hji
            by_cases hval : ω.1 j ⟨min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1), hidx⟩ = true
            · simp only [tsSuccAt, tsFailAt, j, hval, Bool.true_eq_false, true_and, and_false, ↓reduceIte]
            · have hvalf : ω.1 j ⟨min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1), hidx⟩ = false :=
                Bool.eq_false_iff.mpr hval
              simp only [tsSuccAt, tsFailAt, j, hvalf, Bool.false_eq_true, true_and, and_true, ↓reduceIte, Function.update_self]
          · by_cases hval : ω.1 j ⟨min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1), hidx⟩ = true
            · simp only [j, hji, hval, false_and, ↓reduceIte]
            · have hvalf : ω.1 j ⟨min ((tsStateAt hN hM ω k).1 j + (tsStateAt hN hM ω k).2 j) (M - 1), hidx⟩ = false :=
                Bool.eq_false_iff.mpr hval
              simp only [j, hji, hvalf, Bool.false_eq_true, false_and, ↓reduceIte, Function.update_of_ne (Ne.symm hji)]
        rw [heq]
        exact Measurable.ite ((hch (measurableSet_singleton i)).inter (hrew (measurableSet_singleton false)))
          ((hF i).add measurable_const) (hF i)
    · have heq : ∀ ω : tsSpace N T M, tsStateAt hN hM ω (k + 1) = tsStateAt hN hM ω k := fun ω => by
        conv_lhs => unfold tsStateAt
        rw [dif_neg hk]
      exact ⟨fun i => by
               have h1 : (fun ω : tsSpace N T M => tsSuccAt hN hM ω i (k + 1)) =
                   fun ω => tsSuccAt hN hM ω i k := funext fun ω => by simp only [tsSuccAt, heq]
               rw [h1]; exact ih.1 i,
             fun i => by
               have h1 : (fun ω : tsSpace N T M => tsFailAt hN hM ω i (k + 1)) =
                   fun ω => tsFailAt hN hM ω i k := funext fun ω => by simp only [tsFailAt, heq]
               rw [h1]; exact ih.2 i⟩

private lemma measurable_tsPlaysAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (i : Fin N) (k : ℕ) :
    Measurable (fun ω : tsSpace N T M => tsPlaysAt hN hM ω i k) :=
  ((measurable_tsSuccFail hN hM k).1 i).add ((measurable_tsSuccFail hN hM k).2 i)

private lemma measurable_tsThetaAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (i : Fin N) (t : Fin T) :
    Measurable (fun ω : tsSpace N T M => tsThetaAt hN hM ω i t) := by
  have hS := (measurable_tsSuccFail hN hM t.val).1 i
  have hF := (measurable_tsSuccFail hN hM t.val).2 i
  have hp : Measurable (fun ω : tsSpace N T M =>
      ((⟨min (tsSuccAt hN hM ω i t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)),
       (⟨min (tsFailAt hN hM ω i t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)))) :=
    Measurable.prodMk
      ((measurable_from_top (f := fun n : ℕ => (⟨min n T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)))).comp hS)
      ((measurable_from_top (f := fun n : ℕ => (⟨min n T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)))).comp hF)
  intro s hs
  have heq : (fun ω : tsSpace N T M => tsThetaAt hN hM ω i t) ⁻¹' s =
      ⋃ sf : Fin (T + 1) × Fin (T + 1),
        ((fun ω : tsSpace N T M =>
          ((⟨min (tsSuccAt hN hM ω i t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)),
           (⟨min (tsFailAt hN hM ω i t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (T + 1)))) ⁻¹' {sf}) ∩
        ((fun ω : tsSpace N T M => ω.2 t i sf.1 sf.2) ⁻¹' s) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff, tsThetaAt]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨sf, hsf, h⟩ => by
      have h1 : sf.1 = ⟨min ((tsStateAt hN hM ω t.val).1 i) T, _⟩ := (Prod.mk.inj hsf).1.symm
      have h2 : sf.2 = ⟨min ((tsStateAt hN hM ω t.val).2 i) T, _⟩ := (Prod.mk.inj hsf).2.symm
      rw [← h1, ← h2]; exact h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun sf => (hp (measurableSet_singleton sf)).inter
    (((measurable_pi_apply sf.2).comp ((measurable_pi_apply sf.1).comp
      ((measurable_pi_apply i).comp ((measurable_pi_apply t).comp measurable_snd)))) hs)

private lemma measurable_tsArmAt {N T M : ℕ} (hN : 0 < N) (hM : T ≤ M) (t : Fin T) :
    Measurable (fun ω : tsSpace N T M => tsArmAt hN hM ω t) :=
  measurable_argmaxFin_clean hN _ (fun i => measurable_tsThetaAt hN hM i t)

-- Key independence helper for reward tape and beta tape coordinates
private lemma ts_coord_beta_indep {N T M : ℕ} (μ : Fin N → unitInterval)
    (t : Fin T) (i : Fin N) (s f : Fin (T + 1))
    {A : Set (tsRewardSpace N M)} (hA : MeasurableSet A)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (tsMeasure N T M μ).real (A ×ˢ {u : tsBetaSpace N T | u t i s f ∈ B}) =
      (rewardTapeMeasure N M μ).real A *
        (betaMeasure ((s.val : ℝ) + 1) ((f.val : ℝ) + 1)).real B := by
  haveI : ∀ s' f' : Fin (T + 1), IsProbabilityMeasure (betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1)) :=
    fun s' f' => isProbabilityMeasureBeta (by positivity) (by positivity)
  rw [tsMeasure, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  change (rewardTapeMeasure N M μ).real A * (betaTapeMeasure N T).real {u : tsBetaSpace N T | u t i s f ∈ B} = _
  congr 1
  have hproj : Measure.map (fun u : tsBetaSpace N T => u t i s f) (betaTapeMeasure N T) =
      betaMeasure ((s.val : ℝ) + 1) ((f.val : ℝ) + 1) := by
    unfold betaTapeMeasure
    have h1 := (measurePreserving_eval (fun _ : Fin T =>
      Measure.pi fun _ : Fin N => Measure.pi fun s' : Fin (T + 1) => Measure.pi fun f' : Fin (T + 1) =>
        betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1)) t).map_eq
    have h2 := (measurePreserving_eval (fun _ : Fin N =>
      Measure.pi fun s' : Fin (T + 1) => Measure.pi fun f' : Fin (T + 1) =>
        betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1)) i).map_eq
    have h3 := (measurePreserving_eval (fun s' : Fin (T + 1) =>
      Measure.pi fun f' : Fin (T + 1) =>
        betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1)) s).map_eq
    have h4 := (measurePreserving_eval (fun f' : Fin (T + 1) =>
      betaMeasure ((s.val : ℝ) + 1) ((f'.val : ℝ) + 1)) f).map_eq
    have hm1 : Measurable (fun u : tsBetaSpace N T => u t) := measurable_pi_apply t
    have hm2 : Measurable (fun u : Fin N → Fin (T + 1) → Fin (T + 1) → ℝ => u i) := measurable_pi_apply i
    have hm3 : Measurable (fun u : Fin (T + 1) → Fin (T + 1) → ℝ => u s) := measurable_pi_apply s
    have hm4 : Measurable (fun u : Fin (T + 1) → ℝ => u f) := measurable_pi_apply f
    have hm_1 : Measure.map (fun u : tsBetaSpace N T => u t) (betaTapeMeasure N T) =
        Measure.pi fun _ : Fin N => Measure.pi fun s' : Fin (T + 1) => Measure.pi fun f' : Fin (T + 1) =>
          betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1) := h1
    have hm_2 : Measure.map (fun u : tsBetaSpace N T => u t i) (betaTapeMeasure N T) =
        Measure.pi fun s' : Fin (T + 1) => Measure.pi fun f' : Fin (T + 1) =>
          betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1) := by
      have := Measure.map_map hm2 hm1 (μ := betaTapeMeasure N T)
      exact this.symm.trans (by rw [hm_1]; exact h2)
    have hm_3 : Measure.map (fun u : tsBetaSpace N T => u t i s) (betaTapeMeasure N T) =
        Measure.pi fun f' : Fin (T + 1) => betaMeasure ((s.val : ℝ) + 1) ((f'.val : ℝ) + 1) := by
      have := Measure.map_map hm3 (hm2.comp hm1) (μ := betaTapeMeasure N T)
      dsimp only [Function.comp_def] at this
      exact this.symm.trans (by rw [hm_2]; exact h3)
    have := Measure.map_map hm4 (hm3.comp (hm2.comp hm1)) (μ := betaTapeMeasure N T)
    dsimp only [Function.comp_def] at this
    exact this.symm.trans (by rw [hm_3]; exact h4)
  have heq : {u : tsBetaSpace N T | u t i s f ∈ B} = (fun u => u t i s f) ⁻¹' B := rfl
  have hm_proj : Measurable (fun u : tsBetaSpace N T => u t i s f) :=
    (measurable_pi_apply f).comp ((measurable_pi_apply s).comp
      ((measurable_pi_apply i).comp (measurable_pi_apply t)))
  rw [heq, Measure.real, ← Measure.map_apply hm_proj hB, hproj]; rfl

private lemma rewardTape_two_arms_indep {N M : ℕ} (μ : Fin N → unitInterval)
    {i₀ i₁ : Fin N} (hne : i₀ ≠ i₁)
    {A : Set (Fin M → Bool)} {B : Set (Fin M → Bool)} :
    (rewardTapeMeasure N M μ).real {z | z i₀ ∈ A ∧ z i₁ ∈ B} =
      (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i₀)).real A *
      (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i₁)).real B := by
  have hind := iIndepFun_pi (μ := fun i : Fin N =>
      Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i))
    (X := fun _ (x : Fin M → Bool) => x) (fun _ => measurable_id.aemeasurable)
  have hpair := hind.indepFun hne
  have hm := hpair.measure_inter_preimage_eq_mul A B MeasurableSet.of_discrete MeasurableSet.of_discrete
  have h1 : (rewardTapeMeasure N M μ) ((fun z : tsRewardSpace N M => z i₀) ⁻¹' A) =
      (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i₀)) A := by
    unfold rewardTapeMeasure
    rw [← Measure.map_apply (measurable_pi_apply i₀) MeasurableSet.of_discrete,
        (measurePreserving_eval _ i₀).map_eq]
  have h2 : (rewardTapeMeasure N M μ) ((fun z : tsRewardSpace N M => z i₁) ⁻¹' B) =
      (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i₁)) B := by
    unfold rewardTapeMeasure
    rw [← Measure.map_apply (measurable_pi_apply i₁) MeasurableSet.of_discrete,
        (measurePreserving_eval _ i₁).map_eq]
  show (rewardTapeMeasure N M μ).real
    ((fun z => z i₀) ⁻¹' A ∩ (fun z => z i₁) ⁻¹' B) = _
  rw [Measure.real, show (rewardTapeMeasure N M μ) ((fun z => z i₀) ⁻¹' A ∩ (fun z => z i₁) ⁻¹' B) =
    (rewardTapeMeasure N M μ) ((fun z => z i₀) ⁻¹' A) *
    (rewardTapeMeasure N M μ) ((fun z => z i₁) ⁻¹' B) from hm, h1, h2, ENNReal.toReal_mul]; rfl

private lemma measure_pi_map_fin_le {α : Type*} [MeasurableSpace α] {ℓ M : ℕ} (hℓ : ℓ ≤ M)
    (ν : Measure α) [IsProbabilityMeasure ν] :
    Measure.map (fun w : Fin M → α => fun m : Fin ℓ => w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩)
      (Measure.pi fun _ : Fin M => ν) = Measure.pi fun _ : Fin ℓ => ν := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm_emb : Measurable (fun w : Fin M → α => fun m : Fin ℓ => w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩) :=
    measurable_pi_iff.mpr fun m => measurable_pi_apply _
  rw [Measure.map_apply hm_emb (MeasurableSet.univ_pi hs)]
  let S : Fin M → Set α := fun m => if hm : m.val < ℓ then s ⟨m.val, hm⟩ else Set.univ
  have hpre : (fun w : Fin M → α => fun m : Fin ℓ => w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩) ⁻¹'
      Set.univ.pi s = Set.univ.pi S := by
    ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h m; dsimp only [S]; split_ifs with hm
      · exact h ⟨m.val, hm⟩
      · exact Set.mem_univ _
    · intro h m
      have := h ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩
      simp only [S, dif_pos m.isLt] at this; exact this
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ m : Fin M, ν (S m) = ∏ m : Fin ℓ, ν (s m) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin M)))
      (p := fun m : Fin M => m.val < ℓ) (f := fun m => ν (S m))
    rw [← hsplit]
    have h2 : ∏ m ∈ (Finset.univ : Finset (Fin M)).filter (fun m => ¬ m.val < ℓ), ν (S m) = 1 :=
      Finset.prod_eq_one fun m hm => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        simp [S, dif_neg hm, measure_univ]
    rw [h2, mul_one]
    exact Finset.prod_bij (fun m hm => ⟨m.val, (Finset.mem_filter.mp hm).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun m _ => ⟨⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.isLt⟩, rfl⟩)
      (fun m hm => by simp [S, dif_pos (Finset.mem_filter.mp hm).2])
  exact hprod

private lemma rewardTape_sum_eq_binomPMF {N M : ℕ} (μ : Fin N → unitInterval)
    (i : Fin N) (ℓ : ℕ) (hℓ : ℓ ≤ M) (s : ℕ) :
    (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)).real
      {w | (∑ m : Fin ℓ, if w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ then 1 else 0) = s} =
    binomPMF ℓ (μ i : ℝ) s := by
  let Pℓ : Measure (Fin ℓ → Bool) := Measure.pi fun _ => bernoulliMeasure true false (μ i)
  have hproj : Measure.map (fun w : Fin M → Bool => fun m : Fin ℓ => w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩)
      (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)) = Pℓ :=
    measure_pi_map_fin_le hℓ (bernoulliMeasure true false (μ i))
  have heq : {w : Fin M → Bool | (∑ m : Fin ℓ, if w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ then 1 else 0) = s} =
      (fun w : Fin M → Bool => fun m : Fin ℓ => w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩) ⁻¹'
        {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then 1 else 0) = s} := rfl
  rw [heq, Measure.real, ← Measure.map_apply (by measurability) MeasurableSet.of_discrete, hproj]
  change Pℓ.real {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then 1 else 0) = s} = _
  have h1 := binomCDF_eq_pi_measure ℓ (μ i) (s : ℝ)
  by_cases hs0 : s = 0
  · subst hs0
    have hset : {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then 1 else 0) = 0} =
        {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) ≤ 0} := by
      ext v; simp only [Set.mem_setOf_eq]
      have : (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) =
          ((∑ m : Fin ℓ, if v m then 1 else 0 : ℕ) : ℝ) := by push_cast; rfl
      rw [this]; exact ⟨fun h => by simp [h], fun h => by exact_mod_cast le_antisymm h (Nat.cast_nonneg _)⟩
    rw [hset]; change Pℓ.real {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) ≤ ((0 : ℕ) : ℝ)} = _
    rw [← h1, binomCDF_eq_sum_range]; simp
  · have h2 := binomCDF_eq_pi_measure ℓ (μ i) ((s - 1 : ℕ) : ℝ)
    have hset : {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) ≤ (s : ℝ)} =
        {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) ≤ ((s - 1 : ℕ) : ℝ)} ∪
        {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then 1 else 0) = s} := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_union]
      have hc : (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) =
          ((∑ m : Fin ℓ, if v m then 1 else 0 : ℕ) : ℝ) := by push_cast; rfl
      rw [hc, Nat.cast_le, Nat.cast_le]; omega
    have hdisj : Disjoint
        {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) ≤ ((s - 1 : ℕ) : ℝ)}
        {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then 1 else 0) = s} := by
      rw [Set.disjoint_left]; intro v hle heq'
      have hc : (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) =
          ((∑ m : Fin ℓ, if v m then 1 else 0 : ℕ) : ℝ) := by push_cast; rfl
      simp only [Set.mem_setOf_eq] at hle heq'
      rw [hc, Nat.cast_le] at hle; omega
    have hu := measureReal_union hdisj MeasurableSet.of_discrete (μ := Pℓ)
    rw [← hset, ← h1, ← h2] at hu
    have hdiff : binomCDF ℓ (μ i : ℝ) (s : ℝ) - binomCDF ℓ (μ i : ℝ) ((s - 1 : ℕ) : ℝ) =
        binomPMF ℓ (μ i : ℝ) s := by
      rw [binomCDF_eq_sum_range, binomCDF_eq_sum_range]
      by_cases hsℓ : s ≤ ℓ
      · rw [show min s ℓ = s by omega, show min (s - 1) ℓ = s - 1 by omega,
            show s + 1 = (s - 1 + 1) + 1 by omega, Finset.sum_range_succ,
            show s - 1 + 1 = s by omega]
        ring
      · rw [show min s ℓ = ℓ by omega, show min (s - 1) ℓ = ℓ by omega, sub_self]
        unfold binomPMF; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    linarith

private lemma rewardTape_sum_le_binomCDF {N M : ℕ} (μ : Fin N → unitInterval)
    (i : Fin N) (ℓ : ℕ) (hℓ : ℓ ≤ M) (x : ℝ) :
    (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)).real
      {w | (∑ m : Fin ℓ, if w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ then (1 : ℝ) else 0) ≤ x} =
    binomCDF ℓ (μ i : ℝ) x := by
  let Pℓ : Measure (Fin ℓ → Bool) := Measure.pi fun _ => bernoulliMeasure true false (μ i)
  have hproj : Measure.map (fun w : Fin M → Bool => fun m : Fin ℓ => w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩)
      (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)) = Pℓ :=
    measure_pi_map_fin_le hℓ (bernoulliMeasure true false (μ i))
  have heq : {w : Fin M → Bool | (∑ m : Fin ℓ, if w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ then (1 : ℝ) else 0) ≤ x} =
      (fun w : Fin M → Bool => fun m : Fin ℓ => w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩) ⁻¹'
        {v : Fin ℓ → Bool | (∑ m : Fin ℓ, if v m then (1 : ℝ) else 0) ≤ x} := rfl
  rw [heq, Measure.real, ← Measure.map_apply (by measurability) MeasurableSet.of_discrete, hproj]
  exact (binomCDF_eq_pi_measure ℓ (μ i) x).symm

private lemma rewardTape_sum_range_eq_binomPMF {N M : ℕ} (μ : Fin N → unitInterval)
    (i : Fin N) (ℓ : ℕ) (hℓ : ℓ ≤ M) (s : ℕ) :
    (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)).real
      {w | (∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then 1 else 0) else 0) = s} =
    binomPMF ℓ (μ i : ℝ) s := by
  have hset : {w : Fin M → Bool | (∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then 1 else 0) else 0) = s} =
      {w : Fin M → Bool | (∑ m : Fin ℓ, if w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ then 1 else 0) = s} := by
    ext w; simp only [Set.mem_setOf_eq]
    have hconv : (∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then 1 else 0) else 0) =
        ∑ m : Fin ℓ, if w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ then 1 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => dif_pos (lt_of_lt_of_le m.isLt hℓ)
    rw [hconv]
  rw [hset]; exact rewardTape_sum_eq_binomPMF μ i ℓ hℓ s

private lemma rewardTape_sum_range_le_binomCDF {N M : ℕ} (μ : Fin N → unitInterval)
    (i : Fin N) (ℓ : ℕ) (hℓ : ℓ ≤ M) (x : ℝ) :
    (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)).real
      {w | (∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then (1 : ℝ) else 0) else 0) ≤ x} =
    binomCDF ℓ (μ i : ℝ) x := by
  have hset : {w : Fin M → Bool | (∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then (1 : ℝ) else 0) else 0) ≤ x} =
      {w : Fin M → Bool | (∑ m : Fin ℓ, if w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ then (1 : ℝ) else 0) ≤ x} := by
    ext w; simp only [Set.mem_setOf_eq]
    have heq : (∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then (1 : ℝ) else 0) else 0) =
        ∑ m : Fin ℓ, if w ⟨m.val, lt_of_lt_of_le m.isLt hℓ⟩ then (1 : ℝ) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ => dif_pos (lt_of_lt_of_le m.isLt hℓ)
    rw [heq]
  rw [hset]; exact rewardTape_sum_le_binomCDF μ i ℓ hℓ x

-- Per-arm upper concentration lemma parameterized by ANY arm-0 event S0set
private lemma per_arm_upper_conc_set {N T M : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hM : T ≤ M)
    (μ : Fin N → unitInterval) (i : Fin N) (hi : i ≠ ⟨0, by omega⟩)
    (hgap : (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (t : Fin T) (S0set : Set (Fin M → Bool)) :
    let P := tsMeasure N T M μ
    let Δ := (μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)
    let bad := {ω : tsSpace N T M |
      (μ i : ℝ) + Δ / 2 < tsThetaAt (by omega) hM ω i t ∧
      tsThreshold T Δ ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ)}
    let E0 := {ω : tsSpace N T M | ω.1 ⟨0, by omega⟩ ∈ S0set}
    P.real (bad ∩ E0) ≤ (2 / (T : ℝ) ^ 2) * P.real E0 := by
  intro P Δ bad E0
  have hΔ : 0 < Δ := sub_pos.mpr hgap
  have hμi0 : 0 ≤ (μ i : ℝ) := (μ i).2.1
  have hμi1 : (μ i : ℝ) ≤ 1 := (μ i).2.2
  set p0 := (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ ⟨0, by omega⟩)).real S0set
  have hp0_nn : 0 ≤ p0 := measureReal_nonneg
  have hPE0 : P.real E0 = p0 := by
    have heq : E0 = ((fun z : tsRewardSpace N M => z ⟨0, by omega⟩) ⁻¹' S0set) ×ˢ Set.univ := by
      ext ω; simp [E0]
    rw [heq, show P = (rewardTapeMeasure N M μ).prod (betaTapeMeasure N T) from rfl,
        Measure.real, Measure.prod_prod, measure_univ, mul_one]
    unfold rewardTapeMeasure
    rw [← Measure.map_apply (measurable_pi_apply (⟨0, by omega⟩ : Fin N)) MeasurableSet.of_discrete,
        (measurePreserving_eval _ (⟨0, by omega⟩ : Fin N)).map_eq]
    rfl
  rw [hPE0]
  by_cases hT1 : T = 1
  · subst hT1
    have hle := measureReal_mono (μ := P) (Set.inter_subset_right (s := bad) (t := E0))
    rw [hPE0] at hle; norm_num; linarith
  have hT2 : 2 ≤ T := by omega
  have hLpos : 0 < tsThreshold T Δ := by
    unfold tsThreshold; exact div_pos (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hT2))) (by positivity)
  set L := Nat.ceil (tsThreshold T Δ)
  have hLge1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have hc : tsThreshold T Δ ≤ (L : ℝ) := Nat.le_ceil (tsThreshold T Δ); rw [h0] at hc; simp at hc; linarith)
  have hLexp : ∀ ℓ : ℕ, L ≤ ℓ → Real.exp (-2 * (ℓ : ℝ) * (Δ / 4) ^ 2) ≤ 1 / (T : ℝ) ^ 3 := by
    intro ℓ hℓ
    have hℓL : tsThreshold T Δ ≤ (ℓ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hℓ)
    have harg : -2 * (ℓ : ℝ) * (Δ / 4) ^ 2 ≤ -3 * Real.log (T : ℝ) := by
      unfold tsThreshold at hℓL
      have h' : 24 * Real.log (T : ℝ) ≤ (ℓ : ℝ) * Δ ^ 2 := (div_le_iff₀ (by positivity)).mp hℓL
      nlinarith
    calc Real.exp (-2 * (ℓ : ℝ) * (Δ / 4) ^ 2)
        ≤ Real.exp (-3 * Real.log (T : ℝ)) := Real.exp_le_exp.mpr harg
      _ = 1 / (T : ℝ) ^ 3 := by
          rw [show -3 * Real.log (T : ℝ) = -(3 * Real.log (T : ℝ)) by ring, Real.exp_neg,
              show 3 * Real.log (T : ℝ) = Real.log ((T : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by positivity), one_div]
  let empSum : ℕ → (Fin M → Bool) → ℝ := fun ℓ w =>
    ∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then (1 : ℝ) else 0) else 0
  have hbad_sub : bad ∩ E0 ⊆
      (⋃ ℓ ∈ (Finset.Icc L t.val),
        {ω : tsSpace N T M | ((ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < empSum ℓ (ω.1 i)) ∧ ω.1 ⟨0, by omega⟩ ∈ S0set}) ∪
      (⋃ ℓ ∈ (Finset.Icc L t.val),
        ⋃ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (s : ℝ) ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)),
          {ω : tsSpace N T M |
            ω.1 ⟨0, by omega⟩ ∈ S0set ∧
            (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
            (s : ℝ) / (ℓ : ℝ) + Δ / 4 < ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
              ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩}) := by
    intro ω ⟨⟨hθ, hplay⟩, hS⟩
    set ℓ := tsPlaysAt (by omega) hM ω i t.val
    have hℓ_le_t : ℓ ≤ t.val := tsPlaysAt_le (by omega) hM ω i t.val (le_of_lt t.isLt)
    have hℓ_ge_L : L ≤ ℓ := Nat.ceil_le.mpr hplay
    have hℓ_mem : ℓ ∈ Finset.Icc L t.val := Finset.mem_Icc.mpr ⟨hℓ_ge_L, hℓ_le_t⟩
    set s := tsSuccAt (by omega) hM ω i t.val
    have hs_eq : s = ∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0 :=
      tsSuccAt_eq_tape_sum (by omega) hM ω i t.val (le_of_lt t.isLt)
    have hs_le_ℓ : s ≤ ℓ := by change tsSuccAt _ _ _ _ _ ≤ tsSuccAt _ _ _ _ _ + tsFailAt _ _ _ _ _; omega
    by_cases hA : (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < (s : ℝ)
    · left; refine Set.mem_biUnion hℓ_mem ⟨?_, hS⟩
      have heq : empSum ℓ (ω.1 i) = (s : ℝ) := by
        rw [hs_eq]; push_cast
        refine Finset.sum_congr rfl fun m _ => by
          by_cases hm : m < M
          · simp only [dif_pos hm]; split_ifs <;> simp
          · simp only [dif_neg hm, Nat.cast_zero]
      linarith
    · right; push_neg at hA
      refine Set.mem_biUnion hℓ_mem (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hA⟩) ⟨hS, hs_eq.symm, ?_⟩)
      have hθ_eq : tsThetaAt (by omega) hM ω i t =
          ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
            ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
        unfold tsThetaAt
        have hfail : tsFailAt (by omega) hM ω i t.val = ℓ - s := by
          change tsFailAt _ _ _ _ _ = (tsSuccAt _ _ _ _ _ + tsFailAt _ _ _ _ _) - tsSuccAt _ _ _ _ _; omega
        have hf1 : (tsStateAt (by omega) hM ω t.val).2 i = ℓ - s := hfail
        exact congrArg (fun x => ω.2 t i _ x) (Fin.ext (congrArg (fun x => min x T) hf1))
      rw [← hθ_eq]
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
      have hdiv : (s : ℝ) / (ℓ : ℝ) ≤ (μ i : ℝ) + Δ / 4 := (div_le_iff₀ hℓpos).mpr (by linarith)
      linarith
  have hm_u1 : P.real (⋃ ℓ ∈ (Finset.Icc L t.val),
      {ω : tsSpace N T M | ((ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < empSum ℓ (ω.1 i)) ∧ ω.1 ⟨0, by omega⟩ ∈ S0set}) ≤
      (1 / (T : ℝ) ^ 2) * p0 := by
    calc _ ≤ ∑ ℓ ∈ Finset.Icc L t.val,
            P.real {ω : tsSpace N T M | ((ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < empSum ℓ (ω.1 i)) ∧ ω.1 ⟨0, by omega⟩ ∈ S0set} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ ℓ ∈ Finset.Icc L t.val,
            (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)).real
              {w | (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < empSum ℓ w} * p0 := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          have heq : {ω : tsSpace N T M | ((ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < empSum ℓ (ω.1 i)) ∧ ω.1 ⟨0, by omega⟩ ∈ S0set} =
              {z : tsRewardSpace N M | z ⟨0, by omega⟩ ∈ S0set ∧
                z i ∈ {w | (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < empSum ℓ w}} ×ˢ Set.univ := by
            ext ω; simp [and_comm]
          rw [heq, show P = (rewardTapeMeasure N M μ).prod (betaTapeMeasure N T) from rfl,
              Measure.real, Measure.prod_prod, measure_univ, mul_one]
          change (rewardTapeMeasure N M μ).real _ = _
          rw [rewardTape_two_arms_indep μ (Ne.symm hi), mul_comm]
      _ ≤ ∑ ℓ ∈ Finset.Icc L t.val, (1 / (T : ℝ) ^ 3) * p0 := by
          refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_right ?_ hp0_nn
          have hℓL : L ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have hℓM : ℓ ≤ M := by have := (Finset.mem_Icc.mp hℓ).2; have := t.isLt; omega
          let Pi := Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)
          have hcompl : Pi.real {w | (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < empSum ℓ w} =
              1 - Pi.real {w | empSum ℓ w ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)} := by
            have := probReal_compl_eq_one_sub (μ := Pi)
              (s := {w | empSum ℓ w ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)}) MeasurableSet.of_discrete
            have hc : {w | empSum ℓ w ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)}ᶜ =
                {w | (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) < empSum ℓ w} := by ext w; simp [not_le]
            rwa [hc] at this
          rw [hcompl, rewardTape_sum_range_le_binomCDF μ i ℓ hℓM]
          have hch := (aux_proof_8 ℓ (μ i : ℝ) (Δ / 4) hμi0 hμi1 (by positivity)).2.1
          rw [show (ℓ : ℝ) * (μ i : ℝ) + (ℓ : ℝ) * (Δ / 4) = (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4) by ring] at hch
          exact hch.trans (hLexp ℓ hℓL)
      _ ≤ (1 / (T : ℝ) ^ 2) * p0 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hp0_nn
          have hcard : (Finset.Icc L t.val).card ≤ T := by simp only [Nat.card_Icc]; have := t.isLt; omega
          calc ((Finset.Icc L t.val).card : ℝ) * (1 / (T : ℝ) ^ 3)
              ≤ (T : ℝ) * (1 / (T : ℝ) ^ 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = 1 / (T : ℝ) ^ 2 := by
                have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
                field_simp [hTne]
  have hm_u2 : P.real (⋃ ℓ ∈ (Finset.Icc L t.val),
      ⋃ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (s : ℝ) ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)),
        {ω : tsSpace N T M |
          ω.1 ⟨0, by omega⟩ ∈ S0set ∧
          (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
          (s : ℝ) / (ℓ : ℝ) + Δ / 4 < ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
            ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩}) ≤
      (1 / (T : ℝ) ^ 2) * p0 := by
    calc _ ≤ ∑ ℓ ∈ Finset.Icc L t.val,
            ∑ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (s : ℝ) ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)),
              P.real {ω : tsSpace N T M |
                ω.1 ⟨0, by omega⟩ ∈ S0set ∧
                (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
                (s : ℝ) / (ℓ : ℝ) + Δ / 4 < ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩} :=
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ ℓ ∈ Finset.Icc L t.val, (1 / (T : ℝ) ^ 3) * p0 := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓL : L ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have hℓt : ℓ ≤ t.val := (Finset.mem_Icc.mp hℓ).2
          have hℓM : ℓ ≤ M := by have := t.isLt; omega
          have hterm : ∀ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (s : ℝ) ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)),
              P.real {ω : tsSpace N T M |
                ω.1 ⟨0, by omega⟩ ∈ S0set ∧
                (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
                (s : ℝ) / (ℓ : ℝ) + Δ / 4 < ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩} ≤
              (1 / (T : ℝ) ^ 3) * binomPMF ℓ (μ i : ℝ) s * p0 := by
            intro s hs
            have hsℓ : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
            set p := (s : ℝ) / (ℓ : ℝ) + Δ / 4
            have hms : min s T = s := Nat.min_eq_left (by have := t.isLt; omega)
            have hml : min (ℓ - s) T = ℓ - s := Nat.min_eq_left (by have := t.isLt; omega)
            have heq : {ω : tsSpace N T M |
                ω.1 ⟨0, by omega⟩ ∈ S0set ∧
                (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
                p < ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩} =
                {z : tsRewardSpace N M | z ⟨0, by omega⟩ ∈ S0set ∧
                  z i ∈ {w | (∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then 1 else 0) else 0) = s}} ×ˢ
                {u : tsBetaSpace N T | u t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ ∈ Set.Ioi p} := by
              ext ω; simp [and_assoc]
            rw [heq, ts_coord_beta_indep μ t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  MeasurableSet.of_discrete measurableSet_Ioi,
                rewardTape_two_arms_indep μ (Ne.symm hi),
                rewardTape_sum_range_eq_binomPMF μ i ℓ hℓM s]
            simp only [hms, hml]
            have htail : (betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)).real (Set.Ioi p) ≤
                1 / (T : ℝ) ^ 3 := by
              haveI : IsProbabilityMeasure (betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)) :=
                isProbabilityMeasureBeta (by positivity) (by positivity)
              have hc : (betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)).real (Set.Ioi p) =
                  1 - betaCDF (s + 1) (ℓ - s + 1) p := by
                have := probReal_compl_eq_one_sub
                  (μ := betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)) (s := Set.Iic p) measurableSet_Iic
                have hci : (Set.Iic p)ᶜ = Set.Ioi p := by ext x; simp
                rw [hci] at this; unfold betaCDF; push_cast; linarith
              rw [hc]
              by_cases hp1 : 1 ≤ p
              · rw [betaCDF_one_of_ge (s + 1) (ℓ - s + 1) (by omega) (by omega) hp1, sub_self]; positivity
              · have hp0 : 0 ≤ p := by dsimp [p]; positivity
                have hp_lt1 : p ≤ 1 := le_of_not_ge hp1
                have hbb := aux_proof_9 (s + 1) (ℓ - s + 1) (by omega) (by omega) p hp0 hp_lt1
                rw [show s + 1 + (ℓ - s + 1) - 1 = ℓ + 1 by omega, Nat.add_sub_cancel] at hbb
                rw [hbb, show 1 - (1 - binomCDF (ℓ + 1) p (s : ℝ)) = binomCDF (ℓ + 1) p (s : ℝ) by ring]
                have hle := binomCDF_succ_le ℓ hp0 hp_lt1 (s : ℝ)
                have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
                have hseq : (s : ℝ) = (ℓ : ℝ) * p - (ℓ : ℝ) * (Δ / 4) := by
                  dsimp [p]; field_simp [ne_of_gt hℓpos]; ring
                have hch := (aux_proof_8 ℓ p (Δ / 4) hp0 hp_lt1 (by positivity)).1
                rw [← hseq] at hch
                exact hle.trans (hch.trans (hLexp ℓ hℓL))
            calc (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ ⟨0, by omega⟩)).real S0set *
                    binomPMF ℓ (μ i : ℝ) s *
                    (betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)).real (Set.Ioi p)
                ≤ (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ ⟨0, by omega⟩)).real S0set *
                    binomPMF ℓ (μ i : ℝ) s * (1 / (T : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_left htail (mul_nonneg hp0_nn (binomPMF_nonneg ℓ hμi0 hμi1 s))
              _ = (1 / (T : ℝ) ^ 3) * binomPMF ℓ (μ i : ℝ) s * p0 := by ring
          calc ∑ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (s : ℝ) ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)), _
              ≤ ∑ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (s : ℝ) ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)),
                  (1 / (T : ℝ) ^ 3) * binomPMF ℓ (μ i : ℝ) s * p0 := Finset.sum_le_sum hterm
            _ = (1 / (T : ℝ) ^ 3) *
                  (∑ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (s : ℝ) ≤ (ℓ : ℝ) * ((μ i : ℝ) + Δ / 4)),
                    binomPMF ℓ (μ i : ℝ) s) * p0 := by rw [Finset.mul_sum, Finset.sum_mul]
            _ ≤ (1 / (T : ℝ) ^ 3) * 1 * p0 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun s _ _ => binomPMF_nonneg ℓ hμi0 hμi1 s).trans_eq
                      (binomPMF_sum_eq_one ℓ (μ i : ℝ))) (by positivity)) hp0_nn
            _ = (1 / (T : ℝ) ^ 3) * p0 := by ring
      _ ≤ (1 / (T : ℝ) ^ 2) * p0 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hp0_nn
          have hcard : (Finset.Icc L t.val).card ≤ T := by simp only [Nat.card_Icc]; have := t.isLt; omega
          calc ((Finset.Icc L t.val).card : ℝ) * (1 / (T : ℝ) ^ 3)
              ≤ (T : ℝ) * (1 / (T : ℝ) ^ 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = 1 / (T : ℝ) ^ 2 := by
                have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
                field_simp [hTne]
  have hfinal := (measureReal_mono hbad_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hsum2 : (1 / (T : ℝ) ^ 2) * p0 + (1 / (T : ℝ) ^ 2) * p0 = (2 / (T : ℝ) ^ 2) * p0 := by ring
  linarith [hm_u1, hm_u2, hfinal, hsum2]

private lemma per_arm_upper_conc {N T M : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hM : T ≤ M)
    (μ : Fin N → unitInterval) (i : Fin N) (hi : i ≠ ⟨0, by omega⟩)
    (hgap : (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (t : Fin T) (j s₀ : ℕ) (hj : j ≤ M) :
    let P := tsMeasure N T M μ
    let Δ := (μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)
    let bad := {ω : tsSpace N T M |
      (μ i : ℝ) + Δ / 2 < tsThetaAt (by omega) hM ω i t ∧
      tsThreshold T Δ ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ)}
    let S := tsSuccFirst (by omega) hj
    P.real (bad ∩ {ω | S ω = s₀}) ≤ (2 / (T : ℝ) ^ 2) * P.real {ω | S ω = s₀} :=
  per_arm_upper_conc_set hN hT hM μ i hi hgap t
    {w | (∑ m ∈ Finset.range j, if hm : m < j then (if w ⟨m, by omega⟩ then 1 else 0) else 0) = s₀}

-- === MODULE: M05_Part.lean ===
private lemma per_arm_lower_conc_set {N T M : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hM : T ≤ M)
    (μ : Fin N → unitInterval) (i : Fin N) (hi : i ≠ ⟨0, by omega⟩)
    (hgap : (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (t : Fin T) (S0set : Set (Fin M → Bool)) :
    let P := tsMeasure N T M μ
    let Δ := (μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)
    let bad := {ω : tsSpace N T M |
      tsThetaAt (by omega) hM ω i t < (μ i : ℝ) - Δ / 2 ∧
      tsThreshold T Δ ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ)}
    let E0 := {ω : tsSpace N T M | ω.1 ⟨0, by omega⟩ ∈ S0set}
    P.real (bad ∩ E0) ≤ (2 / (T : ℝ) ^ 2) * P.real E0 := by
  intro P Δ bad E0
  have hΔ : 0 < Δ := sub_pos.mpr hgap
  have hμi0 : 0 ≤ (μ i : ℝ) := (μ i).2.1
  have hμi1 : (μ i : ℝ) ≤ 1 := (μ i).2.2
  set p0 := (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ ⟨0, by omega⟩)).real S0set
  have hp0_nn : 0 ≤ p0 := measureReal_nonneg
  have hPE0 : P.real E0 = p0 := by
    have heq : E0 = ((fun z : tsRewardSpace N M => z ⟨0, by omega⟩) ⁻¹' S0set) ×ˢ Set.univ := by
      ext ω; simp [E0]
    rw [heq, show P = (rewardTapeMeasure N M μ).prod (betaTapeMeasure N T) from rfl,
        Measure.real, Measure.prod_prod, measure_univ, mul_one]
    unfold rewardTapeMeasure
    rw [← Measure.map_apply (measurable_pi_apply (⟨0, by omega⟩ : Fin N)) MeasurableSet.of_discrete,
        (measurePreserving_eval _ (⟨0, by omega⟩ : Fin N)).map_eq]
    rfl
  rw [hPE0]
  by_cases hT1 : T = 1
  · subst hT1
    have hle := measureReal_mono (μ := P) (Set.inter_subset_right (s := bad) (t := E0))
    rw [hPE0] at hle; norm_num; linarith
  have hT2 : 2 ≤ T := by omega
  have hLpos : 0 < tsThreshold T Δ := by
    unfold tsThreshold; exact div_pos (mul_pos (by norm_num) (Real.log_pos (by exact_mod_cast hT2))) (by positivity)
  set L := Nat.ceil (tsThreshold T Δ)
  have hLge1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by
    intro h0; have hc : tsThreshold T Δ ≤ (L : ℝ) := Nat.le_ceil (tsThreshold T Δ); rw [h0] at hc; simp at hc; linarith)
  have hLexp : ∀ ℓ : ℕ, L ≤ ℓ → Real.exp (-2 * (ℓ : ℝ) * (Δ / 4) ^ 2) ≤ 1 / (T : ℝ) ^ 3 := by
    intro ℓ hℓ
    have hℓL : tsThreshold T Δ ≤ (ℓ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hℓ)
    have harg : -2 * (ℓ : ℝ) * (Δ / 4) ^ 2 ≤ -3 * Real.log (T : ℝ) := by
      unfold tsThreshold at hℓL
      have h' : 24 * Real.log (T : ℝ) ≤ (ℓ : ℝ) * Δ ^ 2 := (div_le_iff₀ (by positivity)).mp hℓL
      nlinarith
    calc Real.exp (-2 * (ℓ : ℝ) * (Δ / 4) ^ 2)
        ≤ Real.exp (-3 * Real.log (T : ℝ)) := Real.exp_le_exp.mpr harg
      _ = 1 / (T : ℝ) ^ 3 := by
          rw [show -3 * Real.log (T : ℝ) = -(3 * Real.log (T : ℝ)) by ring, Real.exp_neg,
              show 3 * Real.log (T : ℝ) = Real.log ((T : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
              Real.exp_log (by positivity), one_div]
  let empSum : ℕ → (Fin M → Bool) → ℝ := fun ℓ w =>
    ∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then (1 : ℝ) else 0) else 0
  have hbad_sub : bad ∩ E0 ⊆
      (⋃ ℓ ∈ (Finset.Icc L t.val),
        {ω : tsSpace N T M | empSum ℓ (ω.1 i) < (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ∧ ω.1 ⟨0, by omega⟩ ∈ S0set}) ∪
      (⋃ ℓ ∈ (Finset.Icc L t.val),
        ⋃ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ≤ (s : ℝ)),
          {ω : tsSpace N T M |
            ω.1 ⟨0, by omega⟩ ∈ S0set ∧
            (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
            ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
              ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ < (s : ℝ) / (ℓ : ℝ) - Δ / 4}) := by
    intro ω ⟨⟨hθ, hplay⟩, hS⟩
    set ℓ := tsPlaysAt (by omega) hM ω i t.val
    have hℓ_le_t : ℓ ≤ t.val := tsPlaysAt_le (by omega) hM ω i t.val (le_of_lt t.isLt)
    have hℓ_ge_L : L ≤ ℓ := Nat.ceil_le.mpr hplay
    have hℓ_mem : ℓ ∈ Finset.Icc L t.val := Finset.mem_Icc.mpr ⟨hℓ_ge_L, hℓ_le_t⟩
    set s := tsSuccAt (by omega) hM ω i t.val
    have hs_eq : s = ∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0 :=
      tsSuccAt_eq_tape_sum (by omega) hM ω i t.val (le_of_lt t.isLt)
    have hs_le_ℓ : s ≤ ℓ := by change tsSuccAt _ _ _ _ _ ≤ tsSuccAt _ _ _ _ _ + tsFailAt _ _ _ _ _; omega
    by_cases hA : (s : ℝ) < (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4)
    · left; refine Set.mem_biUnion hℓ_mem ⟨?_, hS⟩
      have heq : empSum ℓ (ω.1 i) = (s : ℝ) := by
        rw [hs_eq]; push_cast
        refine Finset.sum_congr rfl fun m _ => by
          by_cases hm : m < M
          · simp only [dif_pos hm]; split_ifs <;> simp
          · simp only [dif_neg hm, Nat.cast_zero]
      linarith
    · right; push_neg at hA
      refine Set.mem_biUnion hℓ_mem (Set.mem_biUnion
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hA⟩) ⟨hS, hs_eq.symm, ?_⟩)
      have hθ_eq : tsThetaAt (by omega) hM ω i t =
          ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
            ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ := by
        unfold tsThetaAt
        have hfail : tsFailAt (by omega) hM ω i t.val = ℓ - s := by
          change tsFailAt _ _ _ _ _ = (tsSuccAt _ _ _ _ _ + tsFailAt _ _ _ _ _) - tsSuccAt _ _ _ _ _; omega
        have hf1 : (tsStateAt (by omega) hM ω t.val).2 i = ℓ - s := hfail
        exact congrArg (fun x => ω.2 t i _ x) (Fin.ext (congrArg (fun x => min x T) hf1))
      rw [← hθ_eq]
      have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
      have hdiv : (μ i : ℝ) - Δ / 4 ≤ (s : ℝ) / (ℓ : ℝ) := (le_div_iff₀ hℓpos).mpr (by linarith)
      linarith
  have hm_u1 : P.real (⋃ ℓ ∈ (Finset.Icc L t.val),
      {ω : tsSpace N T M | empSum ℓ (ω.1 i) < (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ∧ ω.1 ⟨0, by omega⟩ ∈ S0set}) ≤
      (1 / (T : ℝ) ^ 2) * p0 := by
    calc _ ≤ ∑ ℓ ∈ Finset.Icc L t.val,
            P.real {ω : tsSpace N T M | empSum ℓ (ω.1 i) < (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ∧ ω.1 ⟨0, by omega⟩ ∈ S0set} :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ ℓ ∈ Finset.Icc L t.val,
            (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i)).real
              {w | empSum ℓ w < (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4)} * p0 := by
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          have heq : {ω : tsSpace N T M | empSum ℓ (ω.1 i) < (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ∧ ω.1 ⟨0, by omega⟩ ∈ S0set} =
              {z : tsRewardSpace N M | z ⟨0, by omega⟩ ∈ S0set ∧
                z i ∈ {w | empSum ℓ w < (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4)}} ×ˢ Set.univ := by
            ext ω; simp [and_comm]
          rw [heq, show P = (rewardTapeMeasure N M μ).prod (betaTapeMeasure N T) from rfl,
              Measure.real, Measure.prod_prod, measure_univ, mul_one]
          change (rewardTapeMeasure N M μ).real _ = _
          rw [rewardTape_two_arms_indep μ (Ne.symm hi), mul_comm]
      _ ≤ ∑ ℓ ∈ Finset.Icc L t.val, (1 / (T : ℝ) ^ 3) * p0 := by
          refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_right ?_ hp0_nn
          have hℓL : L ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have hℓM : ℓ ≤ M := by have := (Finset.mem_Icc.mp hℓ).2; have := t.isLt; omega
          have hsub := measureReal_mono (μ := Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ i))
            (s₁ := {w | empSum ℓ w < (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4)})
            (s₂ := {w | empSum ℓ w ≤ (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4)})
            (fun w h => show empSum ℓ w ≤ _ from le_of_lt h)
          rw [rewardTape_sum_range_le_binomCDF μ i ℓ hℓM] at hsub
          have hch := (aux_proof_8 ℓ (μ i : ℝ) (Δ / 4) hμi0 hμi1 (by positivity)).1
          rw [show (ℓ : ℝ) * (μ i : ℝ) - (ℓ : ℝ) * (Δ / 4) = (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) by ring] at hch
          convert hsub.trans (hch.trans (hLexp ℓ hℓL))
      _ ≤ (1 / (T : ℝ) ^ 2) * p0 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hp0_nn
          have hcard : (Finset.Icc L t.val).card ≤ T := by simp only [Nat.card_Icc]; have := t.isLt; omega
          calc ((Finset.Icc L t.val).card : ℝ) * (1 / (T : ℝ) ^ 3)
              ≤ (T : ℝ) * (1 / (T : ℝ) ^ 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = 1 / (T : ℝ) ^ 2 := by
                have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
                field_simp [hTne]
  have hm_u2 : P.real (⋃ ℓ ∈ (Finset.Icc L t.val),
      ⋃ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ≤ (s : ℝ)),
        {ω : tsSpace N T M |
          ω.1 ⟨0, by omega⟩ ∈ S0set ∧
          (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
          ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
            ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ < (s : ℝ) / (ℓ : ℝ) - Δ / 4}) ≤
      (1 / (T : ℝ) ^ 2) * p0 := by
    calc _ ≤ ∑ ℓ ∈ Finset.Icc L t.val,
            ∑ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ≤ (s : ℝ)),
              P.real {ω : tsSpace N T M |
                ω.1 ⟨0, by omega⟩ ∈ S0set ∧
                (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
                ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ < (s : ℝ) / (ℓ : ℝ) - Δ / 4} :=
          (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun _ _ => measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ ℓ ∈ Finset.Icc L t.val, (1 / (T : ℝ) ^ 3) * p0 := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hℓL : L ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          have hℓt : ℓ ≤ t.val := (Finset.mem_Icc.mp hℓ).2
          have hℓM : ℓ ≤ M := by have := t.isLt; omega
          have hterm : ∀ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ≤ (s : ℝ)),
              P.real {ω : tsSpace N T M |
                ω.1 ⟨0, by omega⟩ ∈ S0set ∧
                (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
                ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ < (s : ℝ) / (ℓ : ℝ) - Δ / 4} ≤
              (1 / (T : ℝ) ^ 3) * binomPMF ℓ (μ i : ℝ) s * p0 := by
            intro s hs
            have hsℓ : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
            set p := (s : ℝ) / (ℓ : ℝ) - Δ / 4
            have hms : min s T = s := Nat.min_eq_left (by have := t.isLt; omega)
            have hml : min (ℓ - s) T = ℓ - s := Nat.min_eq_left (by have := t.isLt; omega)
            have heq : {ω : tsSpace N T M |
                ω.1 ⟨0, by omega⟩ ∈ S0set ∧
                (∑ m ∈ Finset.range ℓ, if hm : m < M then (if ω.1 i ⟨m, hm⟩ then 1 else 0) else 0) = s ∧
                ω.2 t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ < p} =
                {z : tsRewardSpace N M | z ⟨0, by omega⟩ ∈ S0set ∧
                  z i ∈ {w | (∑ m ∈ Finset.range ℓ, if hm : m < M then (if w ⟨m, hm⟩ then 1 else 0) else 0) = s}} ×ˢ
                {u : tsBetaSpace N T | u t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ ∈ Set.Iio p} := by
              ext ω; simp [and_assoc]
            rw [heq, ts_coord_beta_indep μ t i ⟨min s T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  ⟨min (ℓ - s) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                  MeasurableSet.of_discrete measurableSet_Iio,
                rewardTape_two_arms_indep μ (Ne.symm hi),
                rewardTape_sum_range_eq_binomPMF μ i ℓ hℓM s]
            simp only [hms, hml]
            have htail : (betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)).real (Set.Iio p) ≤
                1 / (T : ℝ) ^ 3 := by
              have hmono : (betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)).real (Set.Iio p) ≤
                  betaCDF (s + 1) (ℓ - s + 1) p := by
                unfold betaCDF; push_cast
                haveI : IsProbabilityMeasure (betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)) :=
                  isProbabilityMeasureBeta (by positivity) (by positivity)
                exact measureReal_mono Set.Iio_subset_Iic_self
              refine hmono.trans ?_
              by_cases hp0 : p ≤ 0
              · rw [betaCDF_zero_of_le (s + 1) (ℓ - s + 1) hp0]; positivity
              · have hp_pos : 0 ≤ p := le_of_not_ge hp0
                have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 1 ≤ ℓ by omega)
                have hp_le1 : p ≤ 1 := by
                  dsimp [p]
                  have : (s : ℝ) / (ℓ : ℝ) ≤ 1 := (div_le_one hℓpos).mpr (Nat.cast_le.mpr hsℓ)
                  linarith
                have hbb := aux_proof_9 (s + 1) (ℓ - s + 1) (by omega) (by omega) p hp_pos hp_le1
                rw [show s + 1 + (ℓ - s + 1) - 1 = ℓ + 1 by omega, Nat.add_sub_cancel] at hbb
                rw [hbb]
                have hsym : 1 - binomCDF (ℓ + 1) p (s : ℝ) =
                    binomCDF (ℓ + 1) (1 - p) ((ℓ - s : ℕ) : ℝ) := by
                  rw [one_sub_binomCDF_nat_eq_tailGe (ℓ + 1) p s,
                      binomCDF_symm_tail (ℓ + 1) p (by omega)]
                  congr 1; congr 1; exact_mod_cast (show ℓ + 1 - (s + 1) = ℓ - s by omega)
                rw [hsym]
                have hle_ℓ := binomCDF_succ_le ℓ (sub_nonneg.mpr hp_le1) (sub_le_self 1 hp_pos) ((ℓ - s : ℕ) : ℝ)
                have heq_ℓ : ((ℓ - s : ℕ) : ℝ) = (ℓ : ℝ) * (1 - p) - (ℓ : ℝ) * (Δ / 4) := by
                  rw [Nat.cast_sub hsℓ]; dsimp [p]; field_simp [ne_of_gt hℓpos]; ring
                have hch_sym := (aux_proof_8 ℓ (1 - p) (Δ / 4) (sub_nonneg.mpr hp_le1)
                  (sub_le_self 1 hp_pos) (by positivity)).1
                rw [← heq_ℓ] at hch_sym
                exact hle_ℓ.trans (hch_sym.trans (hLexp ℓ hℓL))
            calc (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ ⟨0, by omega⟩)).real S0set *
                    binomPMF ℓ (μ i : ℝ) s *
                    (betaMeasure ((s : ℝ) + 1) (((ℓ - s : ℕ) : ℝ) + 1)).real (Set.Iio p)
                ≤ (Measure.pi fun _ : Fin M => bernoulliMeasure true false (μ ⟨0, by omega⟩)).real S0set *
                    binomPMF ℓ (μ i : ℝ) s * (1 / (T : ℝ) ^ 3) :=
                  mul_le_mul_of_nonneg_left htail (mul_nonneg hp0_nn (binomPMF_nonneg ℓ hμi0 hμi1 s))
              _ = (1 / (T : ℝ) ^ 3) * binomPMF ℓ (μ i : ℝ) s * p0 := by ring
          calc ∑ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ≤ (s : ℝ)), _
              ≤ ∑ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ≤ (s : ℝ)),
                  (1 / (T : ℝ) ^ 3) * binomPMF ℓ (μ i : ℝ) s * p0 := Finset.sum_le_sum hterm
            _ = (1 / (T : ℝ) ^ 3) *
                  (∑ s ∈ (Finset.range (ℓ + 1)).filter (fun s : ℕ => (ℓ : ℝ) * ((μ i : ℝ) - Δ / 4) ≤ (s : ℝ)),
                    binomPMF ℓ (μ i : ℝ) s) * p0 := by rw [Finset.mul_sum, Finset.sum_mul]
            _ ≤ (1 / (T : ℝ) ^ 3) * 1 * p0 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left
                    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                      fun s _ _ => binomPMF_nonneg ℓ hμi0 hμi1 s).trans_eq
                      (binomPMF_sum_eq_one ℓ (μ i : ℝ))) (by positivity)) hp0_nn
            _ = (1 / (T : ℝ) ^ 3) * p0 := by ring
      _ ≤ (1 / (T : ℝ) ^ 2) * p0 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hp0_nn
          have hcard : (Finset.Icc L t.val).card ≤ T := by simp only [Nat.card_Icc]; have := t.isLt; omega
          calc ((Finset.Icc L t.val).card : ℝ) * (1 / (T : ℝ) ^ 3)
              ≤ (T : ℝ) * (1 / (T : ℝ) ^ 3) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = 1 / (T : ℝ) ^ 2 := by
                have hTne : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
                field_simp [hTne]
  have hfinal := (measureReal_mono hbad_sub (measure_ne_top P _)).trans (measureReal_union_le _ _)
  have hsum2 : (1 / (T : ℝ) ^ 2) * p0 + (1 / (T : ℝ) ^ 2) * p0 = (2 / (T : ℝ) ^ 2) * p0 := by ring
  linarith [hm_u1, hm_u2, hfinal, hsum2]

private lemma per_arm_lower_conc {N T M : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hM : T ≤ M)
    (μ : Fin N → unitInterval) (i : Fin N) (hi : i ≠ ⟨0, by omega⟩)
    (hgap : (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (t : Fin T) (j s₀ : ℕ) (hj : j ≤ M) :
    let P := tsMeasure N T M μ
    let Δ := (μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)
    let bad := {ω : tsSpace N T M |
      tsThetaAt (by omega) hM ω i t < (μ i : ℝ) - Δ / 2 ∧
      tsThreshold T Δ ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ)}
    let S := tsSuccFirst (by omega) hj
    P.real (bad ∩ {ω | S ω = s₀}) ≤ (2 / (T : ℝ) ^ 2) * P.real {ω | S ω = s₀} :=
  per_arm_lower_conc_set hN hT hM μ i hi hgap t
    {w | (∑ m ∈ Finset.range j, if hm : m < j then (if w ⟨m, by omega⟩ then 1 else 0) else 0) = s₀}

private lemma measurable_tsSuccFirst {N T M j : ℕ} (hN : 0 < N) (hj : j ≤ M) :
    Measurable (tsSuccFirst (N := N) (T := T) (M := M) (j := j) hN hj) := by
  unfold tsSuccFirst
  refine Finset.measurable_sum _ fun m _ => ?_
  by_cases hm : m < j
  · simp only [dif_pos hm]
    have hmp : Measurable (fun ω : tsSpace N T M => ω.1 ⟨0, hN⟩ ⟨m, by omega⟩) :=
      (measurable_pi_apply (⟨m, by omega⟩ : Fin M)).comp
        ((measurable_pi_apply (⟨0, hN⟩ : Fin N)).comp measurable_fst)
    exact Measurable.ite (hmp (measurableSet_singleton true)) measurable_const measurable_const
  · simp only [dif_neg hm]; exact measurable_const

/-- Proof of Lemma 2 (`Pr(E_2(t)) >= 1 - 2 / T^2`). -/
theorem aux_proof_4 : aux_stmt_4 := by
  intro T hT μ hgap t
  have h := per_arm_upper_conc (N := 2) (T := T) (M := T) (by decide) hT le_rfl μ 1
    (by simp [Fin.ext_iff]) hgap t 0 0 (Nat.zero_le T)
  have hS0 : {ω : tsSpace 2 T T | tsSuccFirst (by decide) (Nat.zero_le T) ω = 0} = Set.univ := by
    ext ω; simp [tsSuccFirst]
  simp only [hS0, Set.inter_univ, probReal_univ, mul_one] at h
  have hc := probReal_compl_eq_one_sub (μ := tsMeasure 2 T T μ) (s := tsEventE2 μ t) (by
    unfold tsEventE2
    exact (measurableSet_le (measurable_tsThetaAt (N := 2) (by decide) le_rfl 1 t) measurable_const).union
      (measurableSet_lt ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val))
        measurable_const))
  have hce : (tsEventE2 μ t)ᶜ =
      {ω : tsSpace 2 T T | (μ 1 : ℝ) + ((μ 0 : ℝ) - (μ 1 : ℝ)) / 2 < tsThetaAt (N := 2) (by decide) le_rfl ω 1 t ∧
        tsThreshold T ((μ 0 : ℝ) - (μ 1 : ℝ)) ≤ (tsPlaysAt (N := 2) (by decide) le_rfl ω 1 t.val : ℝ)} := by
    have heq : tsEventE2 μ t =
        {ω : tsSpace 2 T T | tsThetaAt (N := 2) (by decide) le_rfl ω 1 t ≤ (μ 1 : ℝ) + ((μ 0 : ℝ) - (μ 1 : ℝ)) / 2} ∪
        {ω : tsSpace 2 T T | (tsPlaysAt (N := 2) (by decide) le_rfl ω 1 t.val : ℝ) < tsThreshold T ((μ 0 : ℝ) - (μ 1 : ℝ))} := rfl
    ext ω; rw [heq]; simp [not_or, not_le, not_lt]
  rw [hce] at hc
  have h1 : (tsMeasure 2 T T μ).real {ω : tsSpace 2 T T |
      (μ 1 : ℝ) + ((μ 0 : ℝ) - (μ 1 : ℝ)) / 2 < tsThetaAt (N := 2) (by decide) le_rfl ω 1 t ∧
      tsThreshold T ((μ 0 : ℝ) - (μ 1 : ℝ)) ≤ (tsPlaysAt (N := 2) (by decide) le_rfl ω 1 t.val : ℝ)} ≤
      2 / (T : ℝ) ^ 2 := h
  linarith [hc, h1]

/-- Proof of Lemma 4 (`Pr(E(t)) >= 1 - 4(N-1)/T^2` and conditioned on `s(j) = s`). -/
theorem aux_proof_6 : aux_stmt_6 := by
  intro N T hN hT μ hgap
  have hcond : ∀ (M : ℕ) (hM : T ≤ M) (t : Fin T) (j s : ℕ) (hj : j ≤ M),
      let P := tsMeasure N T M μ
      let S := tsSuccFirst (by omega) hj
      P.real ((tsEventE (by omega) hM μ t)ᶜ ∩ {ω | S ω = s}) ≤
        (4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2) * P.real {ω | S ω = s} := by
    intro M hM t j s hj P S
    have hsub : (tsEventE (by omega) hM μ t)ᶜ ∩ {ω | S ω = s} ⊆
        ⋃ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          (({ω : tsSpace N T M | (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 < tsThetaAt (by omega) hM ω i t ∧
              tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ)} ∩ {ω | S ω = s}) ∪
           ({ω : tsSpace N T M | tsThetaAt (by omega) hM ω i t < (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ∧
              tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ)} ∩ {ω | S ω = s})) := by
      intro ω ⟨hE, hS⟩
      simp only [Set.mem_compl_iff, tsEventE, Set.mem_setOf_eq, not_forall, not_and_or, not_le] at hE
      rcases hE with ⟨i, ⟨hi0, hplay⟩, hbad⟩
      refine Set.mem_biUnion (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩) ?_
      rcases hbad with hlo | hhi
      · right; exact ⟨⟨hlo, hplay⟩, hS⟩
      · left; exact ⟨⟨hhi, hplay⟩, hS⟩
    calc P.real ((tsEventE (by omega) hM μ t)ᶜ ∩ {ω | S ω = s})
        ≤ ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            ((2 / (T : ℝ) ^ 2) * P.real {ω | S ω = s} +
             (2 / (T : ℝ) ^ 2) * P.real {ω | S ω = s}) := by
          refine (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
          refine Finset.sum_le_sum fun i hi => (measureReal_union_le _ _).trans ?_
          have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
          exact add_le_add (per_arm_upper_conc hN hT hM μ i hne (hgap i hne) t j s hj)
            (per_arm_lower_conc hN hT hM μ i hne (hgap i hne) t j s hj)
      _ = (4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2) * P.real {ω | S ω = s} := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  have hmeasE : ∀ (M : ℕ) (hM : T ≤ M) (t : Fin T),
      MeasurableSet (tsEventE (by omega) hM μ t) := by
    intro M hM t
    rw [show tsEventE (by omega) hM μ t = ⋂ i : Fin N, {ω : tsSpace N T M |
      tsInSaturated (by omega) hM μ ω t.val i →
      (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) hM ω i t ∧
      tsThetaAt (by omega) hM ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2} by
      ext ω; simp [tsEventE]]
    refine MeasurableSet.iInter fun i => ?_
    have hplay : Measurable (fun ω : tsSpace N T M => tsPlaysAt (by omega) hM ω i t.val) :=
      measurable_tsPlaysAt (by omega) hM i t.val
    have hθ : Measurable (fun ω : tsSpace N T M => tsThetaAt (by omega) hM ω i t) :=
      measurable_tsThetaAt (by omega) hM i t
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp [tsInSaturated]
    · have h1 : MeasurableSet {ω : tsSpace N T M |
          tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ)} :=
        measurableSet_le measurable_const ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp hplay)
      simp only [tsInSaturated, hi, ne_eq, not_false_eq_true, true_and]
      rw [show {ω : tsSpace N T M |
          tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ) →
          (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) hM ω i t ∧
          tsThetaAt (by omega) hM ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2} =
        {ω : tsSpace N T M |
          tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) hM ω i t.val : ℝ)}ᶜ ∪
        ({ω | (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) hM ω i t} ∩
         {ω | tsThetaAt (by omega) hM ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2})
        by ext ω; simp [imp_iff_not_or]]
      exact h1.compl.union ((measurableSet_le measurable_const hθ).inter (measurableSet_le hθ measurable_const))
  constructor
  · intro t
    have h := hcond T le_rfl t 0 0 (Nat.zero_le T)
    have hS0 : {ω : tsSpace N T T | tsSuccFirst (by omega) (Nat.zero_le T) ω = 0} = Set.univ := by
      ext ω; simp [tsSuccFirst]
    simp only [hS0, Set.inter_univ, probReal_univ, mul_one] at h
    have hc := probReal_compl_eq_one_sub (μ := tsMeasure N T T μ) (hmeasE T le_rfl t)
    linarith
  · intro t j s _ M hM hj P S hPpos
    have h := hcond M hM t j s hj
    have hsplit : P.real (tsEventE (by omega) hM μ t ∩ {ω | S ω = s}) +
        P.real ((tsEventE (by omega) hM μ t)ᶜ ∩ {ω | S ω = s}) = P.real {ω | S ω = s} := by
      have hd : Disjoint (tsEventE (by omega) hM μ t ∩ {ω | S ω = s})
          ((tsEventE (by omega) hM μ t)ᶜ ∩ {ω | S ω = s}) :=
        Set.disjoint_left.mpr fun ω h1 h2 => h2.1 h1.1
      have hu : (tsEventE (by omega) hM μ t ∩ {ω | S ω = s}) ∪
          ((tsEventE (by omega) hM μ t)ᶜ ∩ {ω | S ω = s}) = {ω | S ω = s} := by
        ext ω; simp; tauto
      rw [← measureReal_union hd ((hmeasE M hM t).compl.inter
        (measurable_tsSuccFirst (by omega) hj (measurableSet_singleton s))), hu]
    rw [le_div_iff₀ hPpos]; linarith

-- Prefix/suffix independence for arm 0's beta tape at (s, j - s)
private lemma ts_beta_suffix_indep {N T M : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (t₁ : ℕ) (s f : Fin (T + 1)) (m : ℕ) (hm : t₁ + m < T) (y : ℝ)
    {A : Set (tsSpace N T M)} (hA_meas : MeasurableSet A)
    (hA_dep : ∀ ω ω' : tsSpace N T M, ω.1 = ω'.1 →
      (∀ t : Fin T, t.val < t₁ → ω.2 t = ω'.2 t) → (ω ∈ A ↔ ω' ∈ A)) :
    (tsMeasure N T M μ).real
      (A ∩ {ω : tsSpace N T M | ∀ r : Fin (m + 1),
        ω.2 ⟨t₁ + r.val, by omega⟩ ⟨0, hN⟩ s f ≤ y}) =
    (tsMeasure N T M μ).real A *
      (betaCDF (s.val + 1) (f.val + 1) y) ^ (m + 1) := by
  haveI : ∀ s' f' : Fin (T + 1),
      IsProbabilityMeasure (betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1)) :=
    fun s' f' => isProbabilityMeasureBeta (by positivity) (by positivity)
  let B : Set (tsBetaSpace N T) := {u | ∀ r : Fin (m + 1), u ⟨t₁ + r.val, by omega⟩ ⟨0, hN⟩ s f ≤ y}
  have hB_meas : MeasurableSet B := by
    rw [show B = ⋂ r : Fin (m + 1), {u : tsBetaSpace N T |
      u ⟨t₁ + r.val, by omega⟩ ⟨0, hN⟩ s f ≤ y} by ext u; simp [B]]
    exact MeasurableSet.iInter fun r => measurableSet_le
      ((measurable_pi_apply f).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply (⟨0, hN⟩ : Fin N)).comp (measurable_pi_apply (⟨t₁ + r.val, by omega⟩ : Fin T)))))
      measurable_const
  let p : Fin T → Prop := fun t => t.val < t₁
  letI : DecidablePred p := inferInstance
  let α : Fin T → Type := fun _ => Fin N → Fin (T + 1) → Fin (T + 1) → ℝ
  let νβ : Measure (Fin N → Fin (T + 1) → Fin (T + 1) → ℝ) :=
    Measure.pi fun _ => Measure.pi fun s' => Measure.pi fun f' =>
      betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T => νβ) p
  let A_eq : Set (tsRewardSpace N M × ((t : {t : Fin T // p t}) → α t.val)) :=
    {x | (x.1, fun t : Fin T => if h : p t then x.2 ⟨t, h⟩ else fun _ _ _ => 0) ∈ A}
  let B_eq : Set ((t : {t : Fin T // ¬ p t}) → α t.val) :=
    {v | ∀ r : Fin (m + 1),
      v ⟨⟨t₁ + r.val, by omega⟩, by dsimp [p]; omega⟩ ⟨0, hN⟩ s f ≤ y}
  have hB_eq_meas : MeasurableSet B_eq := by
    rw [show B_eq = ⋂ r : Fin (m + 1), {v : (t : {t : Fin T // ¬ p t}) → α t.val |
      v ⟨⟨t₁ + r.val, by omega⟩, by dsimp [p]; omega⟩ ⟨0, hN⟩ s f ≤ y} by ext v; simp [B_eq]]
    exact MeasurableSet.iInter fun r => measurableSet_le
      ((measurable_pi_apply f).comp ((measurable_pi_apply s).comp
        ((measurable_pi_apply (⟨0, hN⟩ : Fin N)).comp (measurable_pi_apply _)))) measurable_const
  have hA_eq_meas : MeasurableSet A_eq := by
    refine hA_meas.preimage ?_
    refine Measurable.prodMk measurable_fst ?_
    refine measurable_pi_iff.mpr fun t => ?_
    by_cases h : p t
    · simp only [dif_pos h]; exact (measurable_pi_apply (⟨t, h⟩ : {t : Fin T // p t})).comp measurable_snd
    · simp only [dif_neg h]; exact measurable_const
  let e := (MeasurableEquiv.refl (tsRewardSpace N M)).prodCongr
    (MeasurableEquiv.piEquivPiSubtypeProd α p)
  let e2 := MeasurableEquiv.prodAssoc
    (α := tsRewardSpace N M)
    (β := (t : {t : Fin T // p t}) → α t.val)
    (γ := (t : {t : Fin T // ¬ p t}) → α t.val)
  have hmp_all : MeasurePreserving (e.trans e2.symm) (tsMeasure N T M μ)
      (((rewardTapeMeasure N M μ).prod (Measure.pi fun _ : {t : Fin T // p t} => νβ)).prod
       (Measure.pi fun _ : {t : Fin T // ¬ p t} => νβ)) :=
    ((MeasurePreserving.id _).prod hmp).trans (measurePreserving_prodAssoc _ _ _).symm
  have hpreA : (e.trans e2.symm) ⁻¹' (A_eq ×ˢ Set.univ) = A := by
    ext ω
    change (ω.1, fun t : Fin T => if h : p t then ω.2 t else fun _ _ _ => 0) ∈ A ∧ True ↔ ω ∈ A
    simp only [and_true]
    exact hA_dep _ ω rfl (fun t ht => by simp [p, ht])
  have hpreB : (e.trans e2.symm) ⁻¹' (Set.univ ×ˢ B_eq) = {ω | ω.2 ∈ B} := by
    ext ω
    change True ∧ (∀ r : Fin (m + 1), ω.2 ⟨t₁ + r.val, by omega⟩ ⟨0, hN⟩ s f ≤ y) ↔
      ∀ r : Fin (m + 1), ω.2 ⟨t₁ + r.val, by omega⟩ ⟨0, hN⟩ s f ≤ y
    simp only [true_and]
  have hinter : (e.trans e2.symm) ⁻¹' (A_eq ×ˢ B_eq) = A ∩ {ω | ω.2 ∈ B} := by
    have : A_eq ×ˢ B_eq = (A_eq ×ˢ Set.univ) ∩ (Set.univ ×ˢ B_eq) := by ext x; simp
    rw [this, Set.preimage_inter, hpreA, hpreB]
  have hA_val : (tsMeasure N T M μ).real A =
      ((rewardTapeMeasure N M μ).prod (Measure.pi fun _ : {t : Fin T // p t} => νβ)).real A_eq := by
    rw [← hpreA, Measure.real, Measure.real, hmp_all.measure_preimage (hA_eq_meas.prod MeasurableSet.univ).nullMeasurableSet,
        Measure.prod_prod, measure_univ, mul_one]
  have hAB_val : (tsMeasure N T M μ).real (A ∩ {ω | ω.2 ∈ B}) =
      ((rewardTapeMeasure N M μ).prod (Measure.pi fun _ : {t : Fin T // p t} => νβ)).real A_eq *
      (Measure.pi fun _ : {t : Fin T // ¬ p t} => νβ).real B_eq := by
    rw [← hinter, Measure.real, hmp_all.measure_preimage (hA_eq_meas.prod hB_eq_meas).nullMeasurableSet,
        Measure.prod_prod, ENNReal.toReal_mul]; rfl
  have hB_val : (Measure.pi fun _ : {t : Fin T // ¬ p t} => νβ).real B_eq =
      (betaCDF (s.val + 1) (f.val + 1) y) ^ (m + 1) := by
    let idx : Fin (m + 1) → {t : Fin T // ¬ p t} := fun r => ⟨⟨t₁ + r.val, by omega⟩, by dsimp [p]; omega⟩
    have hinj : Function.Injective idx := by
      intro r₁ r₂ h
      have hv : t₁ + r₁.val = t₁ + r₂.val := congrArg (fun x : {t : Fin T // ¬ p t} => x.val.val) h
      exact Fin.ext (Nat.add_left_cancel hv)
    let Sset : Set (Fin N → Fin (T + 1) → Fin (T + 1) → ℝ) := {u | u ⟨0, hN⟩ s f ≤ y}
    have hBeq_pi : B_eq = (Set.univ.pi fun x : {t : Fin T // ¬ p t} =>
        if x ∈ Finset.univ.image idx then Sset else Set.univ) := by
      ext v; simp only [B_eq, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Sset]
      constructor
      · intro h x; split_ifs with hx
        · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩; exact h r
        · trivial
      · intro h r
        have := h (idx r)
        simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_apply_eq_apply, if_true] at this
        exact this
    rw [hBeq_pi, Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
    have hνβ_S : (νβ Sset).toReal = betaCDF (s.val + 1) (f.val + 1) y := by
      have hproj : Measure.map (fun u : Fin N → Fin (T + 1) → Fin (T + 1) → ℝ => u ⟨0, hN⟩ s f) νβ =
          betaMeasure ((s.val : ℝ) + 1) ((f.val : ℝ) + 1) := by
        have h1 := (measurePreserving_eval (fun _ : Fin N =>
          Measure.pi fun s' : Fin (T + 1) => Measure.pi fun f' : Fin (T + 1) =>
            betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1)) ⟨0, hN⟩).map_eq
        have h2 := (measurePreserving_eval (fun s' : Fin (T + 1) =>
          Measure.pi fun f' : Fin (T + 1) =>
            betaMeasure ((s'.val : ℝ) + 1) ((f'.val : ℝ) + 1)) s).map_eq
        have h3 := (measurePreserving_eval (fun f' : Fin (T + 1) =>
          betaMeasure ((s.val : ℝ) + 1) ((f'.val : ℝ) + 1)) f).map_eq
        calc Measure.map (fun u : Fin N → Fin (T + 1) → Fin (T + 1) → ℝ => u ⟨0, hN⟩ s f) νβ
            = Measure.map (fun u : Fin (T + 1) → ℝ => u f)
                (Measure.map (fun u : Fin (T + 1) → Fin (T + 1) → ℝ => u s)
                  (Measure.map (fun u : Fin N → Fin (T + 1) → Fin (T + 1) → ℝ => u ⟨0, hN⟩) νβ)) := by
              rw [Measure.map_map (measurable_pi_apply s) (measurable_pi_apply (⟨0, hN⟩ : Fin N)),
                  Measure.map_map (measurable_pi_apply f) ((measurable_pi_apply s).comp (measurable_pi_apply (⟨0, hN⟩ : Fin N)))]; rfl
          _ = betaMeasure ((s.val : ℝ) + 1) ((f.val : ℝ) + 1) := by rw [h1, h2, h3]
      have hS_pre : Sset = (fun u : Fin N → Fin (T + 1) → Fin (T + 1) → ℝ => u ⟨0, hN⟩ s f) ⁻¹' Set.Iic y := rfl
      have hmp_sf : Measurable (fun u : Fin N → Fin (T + 1) → Fin (T + 1) → ℝ => u ⟨0, hN⟩ s f) :=
        (measurable_pi_apply f).comp ((measurable_pi_apply s).comp (measurable_pi_apply (⟨0, hN⟩ : Fin N)))
      rw [hS_pre, ← Measure.map_apply hmp_sf measurableSet_Iic, hproj]
      unfold betaCDF Measure.real; push_cast; rfl
    have hval : ∀ x : {t : Fin T // ¬ p t},
        (νβ (if x ∈ Finset.univ.image idx then Sset else Set.univ)).toReal =
        if x ∈ Finset.univ.image idx then betaCDF (s.val + 1) (f.val + 1) y else 1 := by
      intro x; split_ifs
      · exact hνβ_S
      · simp
    simp_rw [hval]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hcard : (Finset.univ.filter (· ∈ Finset.univ.image idx)).card = m + 1 := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_image_of_injective _ hinj,
          Finset.card_univ, Fintype.card_fin]
    rw [hcard]
  change (tsMeasure N T M μ).real (A ∩ {ω | ω.2 ∈ B}) = _
  rw [hAB_val, hA_val, hB_val]

-- Measurability helpers for M, I_j, V_j, gamma_j
private lemma measurable_tsInSaturated {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (t : ℕ) (i : Fin N) :
    MeasurableSet {ω : tsSpace N T T | tsInSaturated hN le_rfl μ ω t i} := by
  unfold tsInSaturated
  by_cases hi : i = ⟨0, hN⟩
  · simp [hi]
  · simp only [hi, ne_eq, not_false_eq_true, true_and]
    exact measurableSet_le measurable_const ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt hN le_rfl i t))

private lemma measurable_tsEventM {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval) (t : Fin T) :
    MeasurableSet {ω : tsSpace N T T | tsEventM hN μ ω t} := by
  rw [show {ω : tsSpace N T T | tsEventM hN μ ω t} = ⋂ i : Fin N,
    ({ω : tsSpace N T T | tsInSaturated hN le_rfl μ ω t.val i}ᶜ ∪
     {ω | (μ i : ℝ) + ((μ ⟨0, hN⟩ : ℝ) - (μ i : ℝ)) / 2 < tsThetaAt hN le_rfl ω ⟨0, hN⟩ t}) by
    ext ω; simp [tsEventM, imp_iff_not_or]]
  refine MeasurableSet.iInter fun (i : Fin N) => ?_
  exact (measurable_tsInSaturated hN μ t.val i).compl.union
    (measurableSet_lt measurable_const (measurable_tsThetaAt hN le_rfl ⟨0, hN⟩ t))

private lemma measurable_tsInInterval {N T : ℕ} (hN : 0 < N) (j : ℕ) (t : Fin T) :
    MeasurableSet {ω : tsSpace N T T | tsInInterval hN ω j t} := by
  unfold tsInInterval
  exact (measurable_tsPlaysAt hN le_rfl ⟨0, hN⟩ t.val (measurableSet_singleton j)).inter
    (measurable_tsArmAt hN le_rfl t (measurableSet_singleton ⟨0, hN⟩)).compl

private lemma measurable_tsIsBestSaturated {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (t : Fin T) (a : Fin N) :
    MeasurableSet {ω : tsSpace N T T | tsIsBestSaturated hN μ ω t a} := by
  rw [show {ω : tsSpace N T T | tsIsBestSaturated hN μ ω t a} =
    {ω : tsSpace N T T | tsInSaturated hN le_rfl μ ω t.val a} ∩
    ⋂ i : Fin N, {ω | tsInSaturated hN le_rfl μ ω t.val i →
      (μ i : ℝ) < (μ a : ℝ) ∨ ((μ i : ℝ) = (μ a : ℝ) ∧ a.val ≤ i.val)} by
    ext ω; simp [tsIsBestSaturated]]
  refine (measurable_tsInSaturated hN μ t.val a).inter ?_
  refine MeasurableSet.iInter fun (i : Fin N) => ?_
  by_cases hcmp : (μ i : ℝ) < (μ a : ℝ) ∨ ((μ i : ℝ) = (μ a : ℝ) ∧ a.val ≤ i.val)
  · rw [show {ω : tsSpace N T T | tsInSaturated hN le_rfl μ ω t.val i →
      (μ i : ℝ) < (μ a : ℝ) ∨ ((μ i : ℝ) = (μ a : ℝ) ∧ a.val ≤ i.val)} = Set.univ by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]; intro _; exact hcmp]
    exact MeasurableSet.univ
  · simp only [hcmp, or_false]; exact (measurable_tsInSaturated hN μ t.val i).compl

private lemma measurable_tsMCountBefore {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (j : ℕ) (t : Fin T) :
    Measurable (fun ω : tsSpace N T T => tsMCountBefore hN μ ω j t) := by
  classical
  have heq : (fun ω : tsSpace N T T => tsMCountBefore hN μ ω j t) =
      fun ω => ∑ s : Fin T,
        if s.val < t.val ∧ tsInInterval hN ω j s ∧ tsEventM hN μ ω s then 1 else 0 := by
    ext ω; unfold tsMCountBefore; simp [Finset.sum_boole]
  rw [heq]
  refine Finset.measurable_sum _ fun s _ => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hst : s.val < t.val
  · simp only [hst, true_and]
    exact (measurable_tsInInterval hN j s).inter (measurable_tsEventM hN μ s)
  · simp [hst]

-- Contiguity of V_j^{ℓ, a}: if t₁ < t₂ < t₃ and t₁, t₃ are in V_j^{ℓ, a}, so is t₂!
private lemma tsInV_contiguous {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (ω : tsSpace N T T) (j ℓ : ℕ) (a : Fin N) {t₁ t₂ t₃ : Fin T}
    (h12 : t₁.val < t₂.val) (h23 : t₂.val < t₃.val)
    (h1 : tsInInterval hN ω j t₁ ∧ ¬ tsEventM hN μ ω t₁ ∧
          tsMCountBefore hN μ ω j t₁ = ℓ ∧ tsIsBestSaturated hN μ ω t₁ a)
    (h3 : tsInInterval hN ω j t₃ ∧ ¬ tsEventM hN μ ω t₃ ∧
          tsMCountBefore hN μ ω j t₃ = ℓ ∧ tsIsBestSaturated hN μ ω t₃ a) :
    tsInInterval hN ω j t₂ ∧ ¬ tsEventM hN μ ω t₂ ∧
    tsMCountBefore hN μ ω j t₂ = ℓ ∧ tsIsBestSaturated hN μ ω t₂ a := by
  have hk_eq : tsPlaysAt hN le_rfl ω ⟨0, hN⟩ t₂.val = j := by
    have m1 := tsPlaysAt_mono hN le_rfl ω ⟨0, hN⟩ (le_of_lt h12)
    have m2 := tsPlaysAt_mono hN le_rfl ω ⟨0, hN⟩ (le_of_lt h23)
    linarith [h1.1.1, h3.1.1]
  have hnot0 : tsArmAt hN le_rfl ω t₂ ≠ ⟨0, hN⟩ := by
    intro h0
    have hs := tsPlaysAt_step hN le_rfl ω ⟨0, hN⟩ t₂
    rw [if_pos h0, hk_eq] at hs
    have m2 := tsPlaysAt_mono hN le_rfl ω ⟨0, hN⟩ (show t₂.val + 1 ≤ t₃.val by omega)
    have h3k := h3.1.1
    omega
  have hinI : tsInInterval hN ω j t₂ := ⟨hk_eq, hnot0⟩
  have hmc_eq : tsMCountBefore hN μ ω j t₂ = ℓ := by
    classical
    have hm1 : tsMCountBefore hN μ ω j t₁ ≤ tsMCountBefore hN μ ω j t₂ :=
      Finset.card_le_card fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨by omega, hs.2⟩
    have hm2 : tsMCountBefore hN μ ω j t₂ ≤ tsMCountBefore hN μ ω j t₃ :=
      Finset.card_le_card fun s hs => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨by omega, hs.2⟩
    omega
  have hnotM : ¬ tsEventM hN μ ω t₂ := by
    classical
    intro hM2
    have hlt : tsMCountBefore hN μ ω j t₂ < tsMCountBefore hN μ ω j t₃ := by
      unfold tsMCountBefore
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
      · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨by omega, hs.2⟩
      · intro heq
        have hmem : t₂ ∈ (Finset.univ : Finset (Fin T)).filter
            (fun s => s.val < t₃.val ∧ tsInInterval hN ω j s ∧ tsEventM hN μ ω s) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h23, hinI, hM2⟩
        have hmem' : t₂ ∈ (Finset.univ : Finset (Fin T)).filter
            (fun s => s.val < t₂.val ∧ tsInInterval hN ω j s ∧ tsEventM hN μ ω s) := by
          have : (Finset.univ : Finset (Fin T)).filter
              (fun s => s.val < t₂.val ∧ tsInInterval hN ω j s ∧ tsEventM hN μ ω s) =
              (Finset.univ : Finset (Fin T)).filter
              (fun s => s.val < t₃.val ∧ tsInInterval hN ω j s ∧ tsEventM hN μ ω s) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hr := Finset.ext_iff.mp heq r
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hr
          exact this ▸ hmem
        exact absurd (Finset.mem_filter.mp hmem').2.1 (lt_irrefl _)
    omega
  have hbest : tsIsBestSaturated hN μ ω t₂ a := by
    have hsat_mono : ∀ i : Fin N, tsInSaturated hN le_rfl μ ω t₁.val i →
        tsInSaturated hN le_rfl μ ω t₂.val i := fun i ⟨hi0, hpl⟩ =>
      ⟨hi0, hpl.trans (Nat.cast_le.mpr (tsPlaysAt_mono hN le_rfl ω i (le_of_lt h12)))⟩
    have hsat_mono2 : ∀ i : Fin N, tsInSaturated hN le_rfl μ ω t₂.val i →
        tsInSaturated hN le_rfl μ ω t₃.val i := fun i ⟨hi0, hpl⟩ =>
      ⟨hi0, hpl.trans (Nat.cast_le.mpr (tsPlaysAt_mono hN le_rfl ω i (le_of_lt h23)))⟩
    exact ⟨hsat_mono a h1.2.2.2.1, fun i hi => h3.2.2.2.2 i (hsat_mono2 i hi)⟩
  exact ⟨hinI, hnotM, hmc_eq, hbest⟩

-- Dependency of tsV event on beta initial segment up to t₁
private lemma tsInV_start_dep {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (j ℓ : ℕ) (a : Fin N) (t₁ : Fin T)
    {ω ω' : tsSpace N T T} (hz : ω.1 = ω'.1)
    (hu : ∀ t : Fin T, t.val < t₁.val → ω.2 t = ω'.2 t) :
    (tsPlaysAt hN le_rfl ω ⟨0, hN⟩ t₁.val = j ∧
     tsMCountBefore hN μ ω j t₁ = ℓ ∧
     tsIsBestSaturated hN μ ω t₁ a) ↔
    (tsPlaysAt hN le_rfl ω' ⟨0, hN⟩ t₁.val = j ∧
     tsMCountBefore hN μ ω' j t₁ = ℓ ∧
     tsIsBestSaturated hN μ ω' t₁ a) := by
  have hst : ∀ k ≤ t₁.val, tsStateAt hN le_rfl ω k = tsStateAt hN le_rfl ω' k := fun k hk =>
    tsStateAt_congr_beta hN le_rfl hz k (fun t ht => hu t (by omega))
  have hpl : ∀ i k, k ≤ t₁.val → tsPlaysAt hN le_rfl ω i k = tsPlaysAt hN le_rfl ω' i k := fun i k hk => by
    simp only [tsPlaysAt, tsSuccAt, tsFailAt, hst k hk]
  have hsat : ∀ i k, k ≤ t₁.val → (tsInSaturated hN le_rfl μ ω k i ↔ tsInSaturated hN le_rfl μ ω' k i) :=
    fun i k hk => by unfold tsInSaturated; rw [hpl i k hk]
  have hθ : ∀ i (s : Fin T), s.val < t₁.val → tsThetaAt hN le_rfl ω i s = tsThetaAt hN le_rfl ω' i s :=
    fun i s hs => by
      simp only [tsThetaAt, hst s.val (le_of_lt hs), hu s hs]
  have harm : ∀ (s : Fin T), s.val < t₁.val → tsArmAt hN le_rfl ω s = tsArmAt hN le_rfl ω' s :=
    fun s hs => by
      simp only [tsArmAt, tsChoose, hst s.val (le_of_lt hs), hu s hs]
  have hmc : tsMCountBefore hN μ ω j t₁ = tsMCountBefore hN μ ω' j t₁ := by
    classical
    unfold tsMCountBefore; congr 1; ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro ⟨hs, hI, hM⟩
    · refine ⟨hs, ⟨by rw [← hpl _ _ (le_of_lt hs)]; exact hI.1, by rw [← harm s hs]; exact hI.2⟩, ?_⟩
      intro i hi; rw [← hθ _ s hs]; exact hM i ((hsat i s.val (le_of_lt hs)).mpr hi)
    · refine ⟨hs, ⟨by rw [hpl _ _ (le_of_lt hs)]; exact hI.1, by rw [harm s hs]; exact hI.2⟩, ?_⟩
      intro i hi; rw [hθ _ s hs]; exact hM i ((hsat i s.val (le_of_lt hs)).mp hi)
  have hbest : tsIsBestSaturated hN μ ω t₁ a ↔ tsIsBestSaturated hN μ ω' t₁ a := by
    unfold tsIsBestSaturated
    simp only [hsat _ t₁.val le_rfl]
  rw [hpl ⟨0, hN⟩ t₁.val le_rfl, hmc, hbest]

-- === MODULE: M06_Part.lean ===
-- Core stopping-time bound for V_j^{ℓ, a} (and |I_j(ℓ)|!) given s(j) = s
private lemma tsV_cond_bound {N T : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T)
    (μ : Fin N → unitInterval)
    (hgap : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (j : ℕ) (hjT : j < T) (s : ℕ) (hsj : s ≤ j) (ℓ : ℕ) (a : Fin N) (ha0 : a ≠ ⟨0, by omega⟩) :
    let P := tsMeasure N T T μ
    let S := tsSuccFirst (by omega) (le_of_lt hjT)
    let ya := (μ a : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) / 2
    (∫ ω in {ω | S ω = s}, (tsV (by omega) μ ω j ℓ a : ℝ) ∂P) ≤
      P.real ({ω | S ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) *
        geomTrialsTruncExp j s ya T := by
  intro P S ya
  classical
  let inV : Fin T → tsSpace N T T → Prop := fun t ω =>
    tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
    tsMCountBefore (by omega) μ ω j t = ℓ ∧ tsIsBestSaturated (by omega) μ ω t a
  have htail_sum : ∀ ω : tsSpace N T T,
      (tsV (by omega) μ ω j ℓ a : ℝ) =
        ∑ m ∈ Finset.range T, if m < tsV (by omega) μ ω j ℓ a then (1 : ℝ) else 0 := by
    intro ω
    have hle : tsV (by omega) μ ω j ℓ a ≤ T := by
      unfold tsV; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
    rw [Finset.sum_boole]
    have hc : ((Finset.range T).filter (fun m => m < tsV (by omega) μ ω j ℓ a)).card =
        tsV (by omega) μ ω j ℓ a := by
      have hf : (Finset.range T).filter (fun m => m < tsV (by omega) μ ω j ℓ a) =
          Finset.range (tsV (by omega) μ ω j ℓ a) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.card_range]
    rw [hc]
  have hint_V : ∀ m : ℕ,
      MeasurableSet {ω : tsSpace N T T | m < tsV (by omega) μ ω j ℓ a} := by
    intro m
    have hmeasV : Measurable (fun ω : tsSpace N T T => tsV (by omega) μ ω j ℓ a) := by
      have heq : (fun ω : tsSpace N T T => tsV (by omega) μ ω j ℓ a) =
          fun ω => ∑ t : Fin T, if inV t ω then 1 else 0 := by
        ext ω; unfold tsV; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
      rw [heq]
      refine Finset.measurable_sum _ fun t _ => Measurable.ite ?_ measurable_const measurable_const
      exact (measurable_tsInInterval (by omega) j t).inter
        ((measurable_tsEventM (by omega) μ t).compl.inter
          (((measurable_tsMCountBefore (by omega) μ j t) (measurableSet_singleton ℓ)).inter
            (measurable_tsIsBestSaturated (by omega) μ t a)))
    exact measurableSet_lt measurable_const hmeasV
  have hS_meas : MeasurableSet {ω : tsSpace N T T | S ω = s} :=
    measurable_tsSuccFirst (by omega) (le_of_lt hjT) (measurableSet_singleton s)
  have hLHS_eq : (∫ ω in {ω | S ω = s}, (tsV (by omega) μ ω j ℓ a : ℝ) ∂P) =
      ∑ m ∈ Finset.range T, P.real ({ω | S ω = s} ∩ {ω | m < tsV (by omega) μ ω j ℓ a}) := by
    simp_rw [htail_sum]
    rw [integral_finsetSum _ fun m _ =>
      Integrable.of_bound (Measurable.aestronglyMeasurable
        (Measurable.ite (hint_V m) measurable_const measurable_const)) 1
        (ae_of_all _ fun ω => by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (fun ω : tsSpace N T T => if m < tsV (by omega) μ ω j ℓ a then (1 : ℝ) else 0) =
        ({ω : tsSpace N T T | m < tsV (by omega) μ ω j ℓ a}).indicator (fun _ => (1 : ℝ)) := by
      ext ω; simp [Set.indicator]
    rw [this, setIntegral_indicator (hint_V m), setIntegral_const, smul_eq_mul, mul_one]
  have hprob_m : ∀ m ∈ Finset.range T,
      P.real ({ω | S ω = s} ∩ {ω | m < tsV (by omega) μ ω j ℓ a}) ≤
        P.real ({ω | S ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) *
          (betaCDF (s + 1) (j - s + 1) ya) ^ (m + 1) := by
    intro m _
    let firstV : Fin T → Set (tsSpace N T T) := fun t₁ =>
      {ω | S ω = s ∧ inV t₁ ω ∧ ∀ t : Fin T, t.val < t₁.val → ¬ inV t ω}
    let preEvt : Fin T → Set (tsSpace N T T) := fun t₁ =>
      {ω | S ω = s ∧
           tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t₁.val = j ∧
           tsMCountBefore (by omega) μ ω j t₁ = ℓ ∧
           tsIsBestSaturated (by omega) μ ω t₁ a ∧
           ∀ t : Fin T, t.val < t₁.val → ¬ inV t ω}
    have hpre_meas : ∀ t₁ : Fin T, MeasurableSet (preEvt t₁) := fun t₁ => by
      rw [show preEvt t₁ = {ω | S ω = s} ∩
        ({ω | tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t₁.val = j} ∩
          ({ω | tsMCountBefore (by omega) μ ω j t₁ = ℓ} ∩
            ({ω | tsIsBestSaturated (by omega) μ ω t₁ a} ∩
              ⋂ t : Fin T, {ω | t.val < t₁.val → ¬ inV t ω}))) by
        ext ω; simp [preEvt]]
      exact hS_meas.inter ((measurable_tsPlaysAt (by omega) le_rfl ⟨0, by omega⟩ t₁.val (measurableSet_singleton j)).inter
        ((measurable_tsMCountBefore (by omega) μ j t₁ (measurableSet_singleton ℓ)).inter
          ((measurable_tsIsBestSaturated (by omega) μ t₁ a).inter
            (MeasurableSet.iInter fun (t : Fin T) => by
              by_cases ht : t.val < t₁.val
              · simp only [ht, forall_true_left]
                exact ((measurable_tsInInterval (by omega) j t).inter
                  ((measurable_tsEventM (by omega) μ t).compl.inter
                    ((measurable_tsMCountBefore (by omega) μ j t (measurableSet_singleton ℓ)).inter
                      (measurable_tsIsBestSaturated (by omega) μ t a)))).compl
              · simp [ht]))))
    have hsub_m : {ω | S ω = s} ∩ {ω | m < tsV (by omega) μ ω j ℓ a} ⊆
        ⋃ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
          preEvt t₁ ∩ {ω | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
            ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩
              ⟨s, by omega⟩ ⟨j - s, by omega⟩ ≤ ya} := by
      intro ω ⟨hS, hVgt⟩
      let Vset : Finset (Fin T) := Finset.univ.filter (fun t => inV t ω)
      have hVcard : m + 1 ≤ Vset.card := by
        have hlt : m < tsV (by omega) μ ω j ℓ a := hVgt
        have heqV : tsV (by omega) μ ω j ℓ a = Vset.card := by
          unfold tsV; congr 1; ext t; simp [Vset, inV]
        omega
      have hVne : Vset.Nonempty := Finset.card_pos.mp (by omega)
      set t₁ := Vset.min' hVne
      set t₃ := Vset.max' hVne
      have ht13 : t₁.val ≤ t₃.val := Finset.min'_le Vset t₃ (Finset.max'_mem Vset hVne)
      have ht₁V : inV t₁ ω := (Finset.mem_filter.mp (Finset.min'_mem Vset hVne)).2
      have ht₃V : inV t₃ ω := (Finset.mem_filter.mp (Finset.max'_mem Vset hVne)).2
      have hspan : t₁.val + m ≤ t₃.val := by
        have hsub : Vset ⊆ Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val) :=
          fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.min'_le Vset t ht, Finset.le_max' Vset t ht⟩
        have hcard_le := Finset.card_le_card hsub
        have hcard_eq : (Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val)).card ≤
            t₃.val - t₁.val + 1 := by
          have : (Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val)).card =
              ((Finset.Icc t₁.val t₃.val)).card :=
            Finset.card_bij (fun t _ => t.val)
              (fun t ht => Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun k hk => ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; have := t₃.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩)
          rw [this, Nat.card_Icc]; omega
        omega
      have ht₁m : t₁.val + m < T := by have := t₃.isLt; omega
      refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₁m⟩) ⟨?_, ?_⟩
      · refine ⟨hS, ht₁V.1.1, ht₁V.2.2.1, ht₁V.2.2.2, fun t ht => ?_⟩
        intro htinV
        have := Finset.min'_le Vset t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htinV⟩)
        omega
      · intro ht₁m r
        have htr_lt : t₁.val + r.val < T := by have := r.isLt; omega
        have htr_inV : inV ⟨t₁.val + r.val, htr_lt⟩ ω := by
          by_cases hr0 : r.val = 0
          · have : (⟨t₁.val + r.val, htr_lt⟩ : Fin T) = t₁ := Fin.ext (by dsimp only; omega)
            rw [this]; exact ht₁V
          · by_cases hre : t₁.val + r.val = t₃.val
            · have : (⟨t₁.val + r.val, htr_lt⟩ : Fin T) = t₃ := Fin.ext hre
              rw [this]; exact ht₃V
            · exact tsInV_contiguous (by omega) μ ω j ℓ a
                (show t₁.val < t₁.val + r.val by omega)
                (show t₁.val + r.val < t₃.val by have := r.isLt; omega) ht₁V ht₃V
        have hnotM := htr_inV.2.1
        unfold tsEventM at hnotM; push_neg at hnotM
        rcases hnotM with ⟨i, hi_sat, hθ_le⟩
        have hya_ge : (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ ya := by
          have hbest := htr_inV.2.2.2.2 i hi_sat
          have hμle : (μ i : ℝ) ≤ (μ a : ℝ) := by rcases hbest with h | ⟨h, _⟩ <;> linarith
          dsimp [ya]; linarith
        have hS_eq : tsSuccAt (by omega) le_rfl ω ⟨0, by omega⟩ (t₁.val + r.val) = s := by
          rw [tsSuccAt_eq_tape_sum (by omega) le_rfl ω ⟨0, by omega⟩ (t₁.val + r.val) (by omega),
              htr_inV.1.1, ← hS]
          unfold S tsSuccFirst
          exact Finset.sum_congr rfl fun k hk => by
            have hklt : k < j := Finset.mem_range.mp hk
            rw [dif_pos (by omega), dif_pos hklt]
        have hF_eq : tsFailAt (by omega) le_rfl ω ⟨0, by omega⟩ (t₁.val + r.val) = j - s := by
          have hp : tsSuccAt (by omega) le_rfl ω ⟨0, by omega⟩ (t₁.val + r.val) +
              tsFailAt (by omega) le_rfl ω ⟨0, by omega⟩ (t₁.val + r.val) = j := htr_inV.1.1
          omega
        have hθ_eq : tsThetaAt (by omega) le_rfl ω ⟨0, by omega⟩ ⟨t₁.val + r.val, by omega⟩ =
            ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩ ⟨s, by omega⟩ ⟨j - s, by omega⟩ := by
          unfold tsThetaAt
          have h1 : min (tsSuccAt (by omega) le_rfl ω ⟨0, by omega⟩ (t₁.val + r.val)) T = s := by
            rw [hS_eq]; exact Nat.min_eq_left (by omega)
          have h2 : min (tsFailAt (by omega) le_rfl ω ⟨0, by omega⟩ (t₁.val + r.val)) T = j - s := by
            rw [hF_eq]; exact Nat.min_eq_left (by omega)
          exact congrArg₂ (ω.2 ⟨t₁.val + r.val, htr_lt⟩ ⟨0, by omega⟩) (Fin.ext h1) (Fin.ext h2)
        linarith
    have hdisj_pre_real : ((Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T) : Set (Fin T)).PairwiseDisjoint
        preEvt := by
      intro t₁ _ t₂ _ hne
      have hlt_or : t₁.val < t₂.val ∨ t₂.val < t₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
      have haux : ∀ u v : Fin T, u.val < v.val → Disjoint (preEvt u) (preEvt v) := by
        intro u v huv
        rw [Set.disjoint_left]; intro ω hu hv
        have hnot0 : tsArmAt (by omega) le_rfl ω u ≠ ⟨0, by omega⟩ := by
          intro h0
          have hs := tsPlaysAt_step (by omega) le_rfl ω ⟨0, by omega⟩ u
          rw [if_pos h0, hu.2.1] at hs
          have hm := tsPlaysAt_mono (by omega) le_rfl ω ⟨0, by omega⟩ (show u.val + 1 ≤ v.val by omega)
          have hv1 := hv.2.1; omega
        have hinI : tsInInterval (by omega) ω j u := ⟨hu.2.1, hnot0⟩
        by_cases hM : tsEventM (by omega) μ ω u
        · have hlt : tsMCountBefore (by omega) μ ω j u < tsMCountBefore (by omega) μ ω j v := by
            unfold tsMCountBefore
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
              exact ⟨by omega, hr.2⟩
            · intro heq
              have hmem : u ∈ (Finset.univ : Finset (Fin T)).filter
                  (fun r => r.val < v.val ∧ tsInInterval (by omega) ω j r ∧ tsEventM (by omega) μ ω r) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hinI, hM⟩
              have hmem' : u ∈ (Finset.univ : Finset (Fin T)).filter
                  (fun r => r.val < u.val ∧ tsInInterval (by omega) ω j r ∧ tsEventM (by omega) μ ω r) := by
                have : (Finset.univ : Finset (Fin T)).filter
                    (fun r => r.val < u.val ∧ tsInInterval (by omega) ω j r ∧ tsEventM (by omega) μ ω r) =
                    (Finset.univ : Finset (Fin T)).filter
                    (fun r => r.val < v.val ∧ tsInInterval (by omega) ω j r ∧ tsEventM (by omega) μ ω r) := by
                  ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp heq r
                exact this ▸ hmem
              exact absurd (Finset.mem_filter.mp hmem').2.1 (lt_irrefl _)
          have hmc_u := hu.2.2.1; have hmc_v := hv.2.2.1; omega
        · exact hv.2.2.2.2 u huv ⟨hinI, hM, hu.2.2.1, hu.2.2.2.1⟩
      rcases hlt_or with h | h
      · exact haux t₁ t₂ h
      · exact (haux t₂ t₁ h).symm
    have hpre_sub_gamma : ∀ t₁ : Fin T, preEvt t₁ ⊆
        {ω | S ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j} := by
      intro t₁ ω hω
      refine ⟨hω.1, ?_⟩
      have hle : tsMCountBefore (by omega) μ ω j t₁ ≤ tsGamma (by omega) μ ω j :=
        Finset.card_le_card fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
      exact (Nat.le_of_eq hω.2.2.1.symm).trans hle
    have hpre_dep : ∀ t₁ : Fin T, ∀ ω ω' : tsSpace N T T, ω.1 = ω'.1 →
        (∀ t : Fin T, t.val < t₁.val → ω.2 t = ω'.2 t) → (ω ∈ preEvt t₁ ↔ ω' ∈ preEvt t₁) := by
      intro t₁ ω ω' hz hu
      have hS_eq' : S ω = S ω' := by unfold S tsSuccFirst; rw [hz]
      have hst_eq := tsInV_start_dep (by omega) μ j ℓ a t₁ hz hu
      have hprev : ∀ t : Fin T, t.val < t₁.val → (inV t ω ↔ inV t ω') := by
        intro t ht
        have hs := tsStateAt_congr_beta (by omega) le_rfl hz t.val (fun r hr => hu r (by omega))
        have hθ : ∀ i, tsThetaAt (by omega) le_rfl ω i t = tsThetaAt (by omega) le_rfl ω' i t :=
          fun i => by simp only [tsThetaAt, hs, hu t ht]
        have harm : tsArmAt (by omega) le_rfl ω t = tsArmAt (by omega) le_rfl ω' t := by
          simp only [tsArmAt, tsChoose, hs, hu t ht]
        have hst_t := tsInV_start_dep (by omega) μ j ℓ a t hz (fun r hr => hu r (by omega))
        have hM_t : tsEventM (by omega) μ ω t ↔ tsEventM (by omega) μ ω' t := by
          unfold tsEventM tsInSaturated tsPlaysAt tsSuccAt tsFailAt
          simp only [hs, hθ]
        unfold inV tsInInterval
        have hpl_t : tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t.val =
            tsPlaysAt (by omega) le_rfl ω' ⟨0, by omega⟩ t.val := by
          simp only [tsPlaysAt, tsSuccAt, tsFailAt, hs]
        have hmc_t : tsMCountBefore (by omega) μ ω j t = tsMCountBefore (by omega) μ ω' j t := by
          unfold tsMCountBefore; congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine and_congr_right fun hst => ?_
          have hss := tsStateAt_congr_beta (by omega) le_rfl hz s.val (fun r hr => hu r (by omega))
          have hθs : tsThetaAt (by omega) le_rfl ω ⟨0, by omega⟩ s = tsThetaAt (by omega) le_rfl ω' ⟨0, by omega⟩ s := by
            simp only [tsThetaAt, hss, hu s (by omega)]
          have has : tsArmAt (by omega) le_rfl ω s = tsArmAt (by omega) le_rfl ω' s := by
            simp only [tsArmAt, tsChoose, hss, hu s (by omega)]
          unfold tsInInterval tsEventM tsInSaturated tsPlaysAt tsSuccAt tsFailAt
          simp only [hss, has, hθs]
        have hbest_t : tsIsBestSaturated (by omega) μ ω t a ↔ tsIsBestSaturated (by omega) μ ω' t a := by
          unfold tsIsBestSaturated tsInSaturated tsPlaysAt tsSuccAt tsFailAt; simp only [hs]
        exact and_congr (and_congr (by rw [hpl_t]) (by rw [harm]))
          (and_congr (not_congr hM_t) (and_congr (by rw [hmc_t]) hbest_t))
      have hpre_rw : ∀ ω₀ : tsSpace N T T, ω₀ ∈ preEvt t₁ ↔
          S ω₀ = s ∧ (tsPlaysAt (by omega) le_rfl ω₀ ⟨0, by omega⟩ t₁.val = j ∧
            tsMCountBefore (by omega) μ ω₀ j t₁ = ℓ ∧ tsIsBestSaturated (by omega) μ ω₀ t₁ a) ∧
          ∀ t : Fin T, t.val < t₁.val → ¬ inV t ω₀ := fun ω₀ => by
        simp only [preEvt, Set.mem_setOf_eq, and_assoc]
      rw [hpre_rw ω, hpre_rw ω']
      exact and_congr (by rw [hS_eq']) (and_congr hst_eq
        (forall_congr' fun t => imp_congr_right fun ht => not_congr (hprev t ht)))
    calc P.real ({ω | S ω = s} ∩ {ω | m < tsV (by omega) μ ω j ℓ a})
        ≤ ∑ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
            P.real (preEvt t₁ ∩ {ω | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
              ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩ ⟨s, by omega⟩ ⟨j - s, by omega⟩ ≤ ya}) :=
          (measureReal_mono hsub_m (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
      _ = ∑ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
            P.real (preEvt t₁) * (betaCDF (s + 1) (j - s + 1) ya) ^ (m + 1) :=
          Finset.sum_congr rfl fun t₁ ht₁ => by
            have htm : t₁.val + m < T := (Finset.mem_filter.mp ht₁).2
            have hset : {ω : tsSpace N T T | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
                ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩ ⟨s, by omega⟩ ⟨j - s, by omega⟩ ≤ ya} =
                {ω : tsSpace N T T | ∀ r : Fin (m + 1),
                ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩ ⟨s, by omega⟩ ⟨j - s, by omega⟩ ≤ ya} := by
              ext ω; simp [htm]
            rw [hset]
            exact ts_beta_suffix_indep (by omega) μ t₁.val ⟨s, by omega⟩ ⟨j - s, by omega⟩ m
              htm ya (hpre_meas t₁) (hpre_dep t₁)
      _ = P.real (⋃ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
            preEvt t₁) * (betaCDF (s + 1) (j - s + 1) ya) ^ (m + 1) := by
          rw [← Finset.sum_mul, measureReal_biUnion_finset hdisj_pre_real (fun t₁ _ => hpre_meas t₁)]
      _ ≤ P.real ({ω | S ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) *
            (betaCDF (s + 1) (j - s + 1) ya) ^ (m + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (betaCDF_nonneg _ _ _) _)
          refine measureReal_mono ?_
          intro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨t₁, _, ht₁⟩
          exact hpre_sub_gamma t₁ ht₁
  rw [hLHS_eq]
  calc ∑ m ∈ Finset.range T, P.real ({ω | S ω = s} ∩ {ω | m < tsV (by omega) μ ω j ℓ a})
      ≤ ∑ m ∈ Finset.range T,
          P.real ({ω | S ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) *
            (betaCDF (s + 1) (j - s + 1) ya) ^ (m + 1) := Finset.sum_le_sum hprob_m
    _ = P.real ({ω | S ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) *
          geomTrialsTruncExp j s ya T := (Finset.mul_sum _ _ _).symm

-- Measure of tsSuccFirst under extended tape equals under T-tape when j < T
private lemma tsSuccFirst_prob_eq {N T M : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval)
    (j s : ℕ) (hjT : j ≤ T) (hjM : j ≤ M) :
    (tsMeasure N T M μ).real {ω | tsSuccFirst hN hjM ω = s} =
      binomPMF j (μ ⟨0, hN⟩ : ℝ) s := by
  have heq : {ω : tsSpace N T M | tsSuccFirst hN hjM ω = s} =
      ((fun z : tsRewardSpace N M => z ⟨0, hN⟩) ⁻¹'
        {w | (∑ m ∈ Finset.range j, if hm : m < M then (if w ⟨m, hm⟩ then 1 else 0) else 0) = s}) ×ˢ Set.univ := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_prod, Set.mem_preimage, Set.mem_univ, and_true, tsSuccFirst]
    have hsum : (∑ m ∈ Finset.range j, if hm : m < j then (if ω.1 ⟨0, hN⟩ ⟨m, by omega⟩ then 1 else 0) else 0) =
        ∑ m ∈ Finset.range j, if hm : m < M then (if ω.1 ⟨0, hN⟩ ⟨m, hm⟩ then 1 else 0) else 0 :=
      Finset.sum_congr rfl fun m hm => by
        have hm' : m < j := Finset.mem_range.mp hm
        rw [dif_pos hm', dif_pos (by omega)]
    rw [hsum]
  rw [heq, tsMeasure, Measure.real, Measure.prod_prod, measure_univ, mul_one]
  unfold rewardTapeMeasure
  rw [← Measure.map_apply (measurable_pi_apply (⟨0, hN⟩ : Fin N)) MeasurableSet.of_discrete,
      (measurePreserving_eval _ (⟨0, hN⟩ : Fin N)).map_eq]
  exact rewardTape_sum_range_eq_binomPMF μ ⟨0, hN⟩ j hjM s

/-- Proof of Lemma 5 (decoupling bound for `V_j^{ℓ, a}`). -/
theorem aux_proof_7 : aux_stmt_7 := by
  intro N T hN hT μ hgap j
  intro P hM hj S P0 lhs rhs
  classical
  by_cases hjT : j < T
  · have hP0_S : ∀ s : ℕ, P0.real {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} =
        P.real {ω | S ω = s} := fun s => by
      rw [tsSuccFirst_prob_eq (by omega) μ j s (le_of_lt hjT) (le_of_lt hjT),
          tsSuccFirst_prob_eq (by omega) μ j s (le_of_lt hjT) hj]
    have hV_le_T : ∀ ω : tsSpace N T T,
        tsGamma (by omega) μ ω j ≤ T := fun ω => by
      unfold tsGamma; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
    have hV_zero_of_gt : ∀ (ω : tsSpace N T T) ℓ a, tsGamma (by omega) μ ω j < ℓ →
        tsV (by omega) μ ω j ℓ a = 0 := fun ω ℓ a hgt => by
      unfold tsV
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hmc := ht.2.2.1
      have hle : tsMCountBefore (by omega) μ ω j t ≤ tsGamma (by omega) μ ω j :=
        Finset.card_le_card fun r hr => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
      omega
    have hmeas_int : ∀ (f : tsSpace N T T → ℝ), Measurable f → (∃ B, ∀ ω, ‖f ω‖ ≤ B) →
        Integrable f P0 := fun f hf ⟨B, hB⟩ =>
      Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ hB)
    have hmeas_V : ∀ ℓ a, Measurable (fun ω : tsSpace N T T => (tsV (by omega) μ ω j ℓ a : ℝ)) := by
      intro ℓ a
      refine (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp ?_
      have heq : (fun ω : tsSpace N T T => tsV (by omega) μ ω j ℓ a) =
          fun ω => ∑ t : Fin T, if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
            tsMCountBefore (by omega) μ ω j t = ℓ ∧ tsIsBestSaturated (by omega) μ ω t a then 1 else 0 := by
        ext ω; unfold tsV; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
      rw [heq]
      refine Finset.measurable_sum _ fun t _ => Measurable.ite
        ((measurable_tsInInterval (by omega) j t).inter
          ((measurable_tsEventM (by omega) μ t).compl.inter
            ((measurable_tsMCountBefore (by omega) μ j t (measurableSet_singleton ℓ)).inter
              (measurable_tsIsBestSaturated (by omega) μ t a))))
        measurable_const measurable_const
    have hlhs_eq : lhs = ∑ s ∈ Finset.range (j + 1),
        ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) *
          ∑ ℓ ∈ Finset.range T,
            ∫ ω in {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s},
              (tsV (by omega) μ ω j ℓ a : ℝ) ∂P0 := by
      have hrew : ∀ ω : tsSpace N T T,
          ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
            ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
              (tsV (by omega) μ ω j ℓ a : ℝ) * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) =
          ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) *
            ∑ ℓ ∈ Finset.range T, (tsV (by omega) μ ω j ℓ a : ℝ) := by
        intro ω
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        have h1 : ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
            (tsV (by omega) μ ω j ℓ a : ℝ) * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) =
            ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) *
            ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (tsV (by omega) μ ω j ℓ a : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h1, ← Finset.mul_sum]
        refine congrArg (((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) * ·) ?_
        by_cases hgt : tsGamma (by omega) μ ω j < T
        · refine Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hnot => ?_
          simp only [Finset.mem_range] at hnot
          simp [hV_zero_of_gt ω ℓ a (by omega)]
        · have heq : tsGamma (by omega) μ ω j = T := le_antisymm (hV_le_T ω) (not_lt.mp hgt)
          rw [heq, Finset.sum_range_succ]
          have hzero : tsV (by omega) μ ω j T a = 0 := by
            unfold tsV
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => ?_)
            have ⟨_, _, hmc, _⟩ := (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact ht :
              tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
              tsMCountBefore (by omega) μ ω j t = T ∧ tsIsBestSaturated (by omega) μ ω t a)
            have hlt : tsMCountBefore (by omega) μ ω j t < T := by
              unfold tsMCountBefore
              calc _ ≤ ((Finset.univ : Finset (Fin T)).filter (fun r => r.val < t.val)).card :=
                    Finset.card_le_card fun r hr => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.1
                _ ≤ ((Finset.univ : Finset (Fin T)).erase t).card :=
                    Finset.card_le_card fun r hr => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr ⊢
                      exact ⟨fun h => by subst h; omega, trivial⟩
                _ = T - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                _ < T := by omega
            omega
          simp [hzero]
      show ∫ ω, _ ∂P0 = _
      simp_rw [hrew]
      have hpart : (Set.univ : Set (tsSpace N T T)) =
          ⋃ s ∈ Finset.range (j + 1), {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} := by
        ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, true_iff]
        refine ⟨tsSuccFirst (by omega) (le_of_lt hjT) ω, ?_, rfl⟩
        unfold tsSuccFirst
        calc _ ≤ ∑ _m ∈ Finset.range j, (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = j := by simp
          _ < j + 1 := by omega
      have hdisj : ((Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint
          (fun s => {ω : tsSpace N T T | tsSuccFirst (by omega) (le_of_lt hjT) ω = s}) := by
        intro s₁ _ s₂ _ hne; show Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
      rw [← setIntegral_univ, hpart, integral_biUnion_finset _ (fun s _ =>
        measurable_tsSuccFirst (by omega) (le_of_lt hjT) (measurableSet_singleton s)) hdisj
        (fun s _ => (hmeas_int _ (Finset.measurable_sum _ fun a _ =>
          (Finset.measurable_sum _ fun ℓ _ => hmeas_V ℓ a).const_mul _)
          ⟨(N : ℝ) * (T : ℝ) * (T : ℝ), fun ω => by
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun a ha =>
              mul_nonneg (sub_nonneg.mpr (le_of_lt (hgap a (Finset.mem_erase.mp ha).1)))
                (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))]
            calc _ ≤ ∑ _a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
                    (1 : ℝ) * ∑ _ℓ ∈ Finset.range T, (T : ℝ) :=
                  Finset.sum_le_sum fun a _ => mul_le_mul
                    (by linarith [(μ ⟨0, by omega⟩).2.2, (μ a).2.1])
                    (Finset.sum_le_sum fun ℓ _ => by
                      have : tsV (by omega) μ ω j ℓ a ≤ T :=
                        (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
                      exact_mod_cast this)
                    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) zero_le_one
              _ ≤ (N : ℝ) * (T : ℝ) * (T : ℝ) := by
                  simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  have hc : (Finset.univ.erase (⟨0, by omega⟩ : Fin N)).card ≤ N :=
                    (Finset.card_erase_le).trans_eq (Fintype.card_fin N)
                  nlinarith [show ((Finset.univ.erase (⟨0, by omega⟩ : Fin N)).card : ℝ) ≤ (N : ℝ) by exact_mod_cast hc]⟩).integrableOn)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_finsetSum _ fun a ha => (hmeas_int _
        ((Finset.measurable_sum _ fun ℓ _ => hmeas_V ℓ a).const_mul _)
        ⟨(T : ℝ) * (T : ℝ), fun ω => by
          have ha0 : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
          rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (le_of_lt (hgap a ha0)))
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _))]
          calc _ ≤ (1 : ℝ) * ∑ _ℓ ∈ Finset.range T, (T : ℝ) :=
                mul_le_mul (by linarith [(μ ⟨0, by omega⟩).2.2, (μ a).2.1])
                  (Finset.sum_le_sum fun ℓ _ => by
                    exact_mod_cast (show tsV (by omega) μ ω j ℓ a ≤ T from
                      (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)))
                  (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) zero_le_one
            _ = (T : ℝ) * (T : ℝ) := by simp⟩).integrableOn]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [integral_const_mul, integral_finsetSum _ fun ℓ _ =>
        (hmeas_int _ (hmeas_V ℓ a) ⟨(T : ℝ), fun ω => by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (show tsV (by omega) μ ω j ℓ a ≤ T from
            (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))⟩).integrableOn]
    rw [hlhs_eq]
    show _ ≤ rhs
    unfold rhs
    refine Finset.sum_le_sum fun s hs => ?_
    rw [dif_pos hjT]
    have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hgamma_sum : ∑ ℓ ∈ Finset.range T,
        P0.real ({ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) ≤
        ∫ ω in {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s},
          ((tsGamma (by omega) μ ω j : ℝ) + 1) ∂P0 := by
      have hmeas_G : ∀ ℓ, MeasurableSet {ω : tsSpace N T T | ℓ ≤ tsGamma (by omega) μ ω j} := by
        intro ℓ
        have hm : Measurable (fun ω : tsSpace N T T => tsGamma (by omega) μ ω j) := by
          have heq : (fun ω : tsSpace N T T => tsGamma (by omega) μ ω j) =
              fun ω => ∑ t : Fin T, if tsInInterval (by omega) ω j t ∧ tsEventM (by omega) μ ω t then 1 else 0 := by
            ext ω; unfold tsGamma; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
          rw [heq]; refine Finset.measurable_sum _ fun t _ =>
            Measurable.ite ((measurable_tsInInterval (by omega) j t).inter (measurable_tsEventM (by omega) μ t))
              measurable_const measurable_const
        exact measurableSet_le measurable_const hm
      have hl : ∑ ℓ ∈ Finset.range T,
          P0.real ({ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) =
          ∫ ω in {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s},
            ∑ ℓ ∈ Finset.range T, (if ℓ ≤ tsGamma (by omega) μ ω j then (1 : ℝ) else 0) ∂P0 := by
        rw [integral_finsetSum _ fun ℓ _ => (hmeas_int _
          (Measurable.ite (hmeas_G ℓ) measurable_const measurable_const)
          ⟨1, fun ω => by split_ifs <;> simp⟩).integrableOn]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        have : (fun ω : tsSpace N T T => if ℓ ≤ tsGamma (by omega) μ ω j then (1 : ℝ) else 0) =
            ({ω | ℓ ≤ tsGamma (by omega) μ ω j}).indicator (fun _ => (1 : ℝ)) := by
          ext ω; simp [Set.indicator]
        rw [this, setIntegral_indicator (hmeas_G ℓ), setIntegral_const, smul_eq_mul, mul_one]
      rw [hl]
      refine setIntegral_mono_on
        ((hmeas_int _ (Finset.measurable_sum _ fun ℓ _ =>
          Measurable.ite (hmeas_G ℓ) measurable_const measurable_const)
          ⟨(T : ℝ), fun ω => by
            rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
            calc _ ≤ ∑ _ℓ ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
              _ = (T : ℝ) := by simp⟩).integrableOn)
        ((hmeas_int _ (((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (by
            have heq : (fun ω : tsSpace N T T => tsGamma (by omega) μ ω j) =
                fun ω => ∑ t : Fin T, if tsInInterval (by omega) ω j t ∧ tsEventM (by omega) μ ω t then 1 else 0 := by
              ext ω; unfold tsGamma; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
            rw [heq]; refine Finset.measurable_sum _ fun t _ =>
              Measurable.ite ((measurable_tsInInterval (by omega) j t).inter (measurable_tsEventM (by omega) μ t))
                measurable_const measurable_const)).add measurable_const)
          ⟨(T : ℝ) + 1, fun ω => by
            dsimp only [Pi.add_apply, Function.comp_def]
            rw [Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one)]
            linarith [show (tsGamma (by omega) μ ω j : ℝ) ≤ (T : ℝ) by exact_mod_cast hV_le_T ω]⟩).integrableOn)
        (measurable_tsSuccFirst (by omega) (le_of_lt hjT) (measurableSet_singleton s))
        fun ω _ => ?_
      rw [Finset.sum_boole]
      have hcard : ((Finset.range T).filter (fun ℓ => ℓ ≤ tsGamma (by omega) μ ω j)).card ≤
          tsGamma (by omega) μ ω j + 1 := by
        calc _ ≤ (Finset.range (tsGamma (by omega) μ ω j + 1)).card :=
              Finset.card_le_card fun ℓ hℓ => by
                simp only [Finset.mem_filter, Finset.mem_range] at hℓ ⊢; omega
          _ = tsGamma (by omega) μ ω j + 1 := Finset.card_range _
      exact_mod_cast hcard
    have hmul_eq : P.real {ω | S ω = s} *
        discCondExp P0 (tsSuccFirst (by omega) (le_of_lt hjT))
          (fun ω => (tsGamma (by omega) μ ω j : ℝ) + 1) s =
        ∫ ω in {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s},
          ((tsGamma (by omega) μ ω j : ℝ) + 1) ∂P0 := by
      rw [← hP0_S s]; unfold discCondExp
      by_cases h0 : P0.real {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} = 0
      · rw [if_pos h0, mul_zero]
        have hzero : P0 {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _)
        exact (setIntegral_measure_zero _ hzero).symm
      · rw [if_neg h0, mul_div_cancel₀ _ h0]
    rw [← mul_assoc, hmul_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    have ha0 : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
    have hΔa : 0 ≤ (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) := sub_nonneg.mpr (le_of_lt (hgap a ha0))
    have hsum_V : ∑ ℓ ∈ Finset.range T,
        ∫ ω in {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s},
          (tsV (by omega) μ ω j ℓ a : ℝ) ∂P0 ≤
        (∫ ω in {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s},
          ((tsGamma (by omega) μ ω j : ℝ) + 1) ∂P0) *
        geomTrialsTruncExp j s ((μ a : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) / 2) T := by
      calc _ ≤ ∑ ℓ ∈ Finset.range T,
              P0.real ({ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) *
              geomTrialsTruncExp j s ((μ a : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) / 2) T :=
            Finset.sum_le_sum fun ℓ _ => tsV_cond_bound hN hT μ hgap j hjT s hsj ℓ a ha0
        _ = (∑ ℓ ∈ Finset.range T,
              P0.real ({ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j})) *
              geomTrialsTruncExp j s ((μ a : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) / 2) T :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hgamma_sum (geomTrialsTruncExp_nonneg _ _ _ _)
    nlinarith
  · -- j >= T: I_j is empty, so tsV = 0, LHS = 0 <= RHS
    have hlhs0 : lhs = 0 := by
      unfold lhs
      have hzero : ∀ ω : tsSpace N T T, ∀ ℓ a, tsV (by omega) μ ω j ℓ a = 0 := by
        intro ω ℓ a; unfold tsV
        refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
        have := tsPlaysAt_le (by omega) le_rfl ω ⟨0, by omega⟩ t.val (le_of_lt t.isLt)
        have hlt := t.isLt; have hI1 := ht.1.1; omega
      simp [hzero]
    rw [hlhs0]
    unfold rhs
    refine Finset.sum_nonneg fun s _ => ?_
    rw [dif_neg hjT]
    refine mul_nonneg measureReal_nonneg (mul_nonneg zero_le_one (Finset.sum_nonneg fun a ha => ?_))
    have ha0 : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
    exact mul_nonneg (sub_nonneg.mpr (le_of_lt (hgap a ha0))) (geomTrialsTruncExp_nonneg _ _ _ _)

-- =========================================================================
-- Part 6: General [0,1] -> Bernoulli reduction, Theorems 1 & 2, Remark 1
-- =========================================================================

private lemma armMean_mem_Icc {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1) = 1) :
    armMean ν ∈ Set.Icc (0 : ℝ) 1 := by
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hc := measure_add_measure_compl (μ := ν) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    rw [hsupp, measure_univ] at hc
    have : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
      have h := ENNReal.add_right_inj ENNReal.one_ne_top |>.mp (hc.trans (add_zero 1).symm)
      exact h
    exact this
  have hint : Integrable (id : ℝ → ℝ) ν :=
    Integrable.of_mem_Icc 0 1 aemeasurable_id hae
  constructor
  · unfold armMean
    exact integral_nonneg_of_ae (by filter_upwards [hae] with x hx; exact hx.1)
  · unfold armMean
    calc ∫ x, x ∂ν ≤ ∫ _, (1 : ℝ) ∂ν :=
          integral_mono_ae hint (integrable_const 1) (by filter_upwards [hae] with x hx; exact hx.2)
      _ = 1 := by simp

private lemma clampUnit_coe_eq_of_mem {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnit r : ℝ) = r := by
  simp [clampUnit, min_eq_right hr.2, max_eq_right hr.1]

private lemma measure_map_pi_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, α i → β i) (hf : ∀ i, Measurable (f i)) :
    Measure.map (fun x i => f i (x i)) (Measure.pi μ) =
      Measure.pi (fun i => Measure.map (f i) (μ i)) := by
  haveI : ∀ i, IsProbabilityMeasure (Measure.map (f i) (μ i)) :=
    fun i => ⟨by rw [Measure.map_apply (hf i) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hm_map : Measurable (fun (x : ∀ i, α i) (i : ι) => f i (x i)) :=
    measurable_pi_iff.mpr fun i => (hf i).comp (measurable_pi_apply i)
  rw [Measure.map_apply hm_map (MeasurableSet.univ_pi hs)]
  have hpre : (fun x i => f i (x i)) ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => f i ⁻¹' s i) := by
    ext x; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => (Measure.map_apply (hf i) (hs i)).symm

private lemma genStepMeasure_map_snd {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsupp : ν (Set.Icc (0 : ℝ) 1) = 1) :
    Measure.map Prod.snd (genStepMeasure ν) = bernoulliMeasure true false (clampUnit (armMean ν)) := by
  classical
  have hae : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]
    have hc := measure_add_measure_compl (μ := ν) (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
    rw [hsupp, measure_univ] at hc
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hc.trans (add_zero 1).symm)
  have hmean := armMean_mem_Icc hsupp
  have hint : Integrable (id : ℝ → ℝ) ν := Integrable.of_mem_Icc 0 1 aemeasurable_id hae
  ext s hs
  rw [Measure.map_apply measurable_snd hs, genStepMeasure,
      Measure.compProd_apply (hs.preimage measurable_snd)]
  have htrue : ∫⁻ r, bernoulliCoinKernel r {true} ∂ν = ENNReal.ofReal (armMean ν) := by
    have heq : (fun r => bernoulliCoinKernel r {true}) =ᵐ[ν] (fun r => ENNReal.ofReal (id r)) := by
      filter_upwards [hae] with r hr
      show bernoulliMeasure true false (clampUnit r) {true} = ENNReal.ofReal r
      rw [bernoulliMeasure_apply, if_pos (by simp), if_neg (by simp),
          ← ENNReal.ofReal_coe_nnreal]
      exact congrArg ENNReal.ofReal (clampUnit_coe_eq_of_mem hr)
      exact MeasurableSet.of_discrete
    rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [hae] with r hr; exact hr.1)]; rfl
  have hfalse : ∫⁻ r, bernoulliCoinKernel r {false} ∂ν = ENNReal.ofReal (1 - armMean ν) := by
    have heq : (fun r => bernoulliCoinKernel r {false}) =ᵐ[ν] (fun r => ENNReal.ofReal (1 - r)) := by
      filter_upwards [hae] with r hr
      show bernoulliMeasure true false (clampUnit r) {false} = ENNReal.ofReal (1 - r)
      rw [bernoulliMeasure_apply, if_neg (by simp), if_pos (by simp),
          ← ENNReal.ofReal_coe_nnreal]
      exact congrArg ENNReal.ofReal (by
        change 1 - (clampUnit r : ℝ) = 1 - r
        rw [clampUnit_coe_eq_of_mem hr])
      exact MeasurableSet.of_discrete
    rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal (f := fun r => 1 - r)
      ((integrable_const 1).sub hint) (by filter_upwards [hae] with r hr; exact sub_nonneg.mpr hr.2)]
    exact congrArg ENNReal.ofReal (by
      change ∫ x, ((1 : ℝ) - id x) ∂ν = 1 - armMean ν
      rw [integral_sub (integrable_const (1 : ℝ)) hint, integral_const]; simp [armMean])
  have hpre : ∀ r : ℝ, Prod.mk r ⁻¹' (Prod.snd ⁻¹' s) = s := fun _ => rfl
  simp_rw [hpre]
  rw [bernoulliMeasure_apply]
  by_cases ht : true ∈ s <;> by_cases hf : false ∈ s
  · have hsu : s = Set.univ := by ext b; cases b <;> simp [ht, hf]
    subst hsu
    have h1 : ∀ r : ℝ, bernoulliCoinKernel r Set.univ = 1 := fun r => measure_univ
    simp only [h1, lintegral_one, measure_univ, Set.mem_univ, ↓reduceIte]
  · have hsu : s = {true} := by ext b; cases b <;> simp [ht, hf]
    subst hsu
    simp only [htrue, Set.mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact congrArg ENNReal.ofReal (clampUnit_coe_eq_of_mem hmean).symm
  · have hsu : s = {false} := by ext b; cases b <;> simp [ht, hf]
    subst hsu
    simp only [hfalse, Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte, zero_add]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact congrArg ENNReal.ofReal (by
      change 1 - armMean ν = 1 - (clampUnit (armMean ν) : ℝ)
      rw [clampUnit_coe_eq_of_mem hmean])
  · have hsu : s = ∅ := by ext b; cases b <;> simp [ht, hf]
    subst hsu; simp
  all_goals exact hs

private lemma genRegretExp_eq_tsRegretExp {N : ℕ} (hN : 0 < N)
    (ν : Fin N → Measure ℝ) (hprob : ∀ i, IsProbabilityMeasure (ν i))
    (hsupp : ∀ i, ν i (Set.Icc (0 : ℝ) 1) = 1) (T : ℕ) :
    genRegretExp hN ν hprob T =
      tsRegretExp hN (fun i => clampUnit (armMean (ν i))) T := by
  letI := hprob
  haveI : ∀ i : Fin N, IsProbabilityMeasure (genStepMeasure (ν i)) := fun i =>
    letI := hprob i
    ⟨by
      rw [genStepMeasure, Measure.compProd_apply MeasurableSet.univ]
      have h1 : ∀ r : ℝ, bernoulliCoinKernel r Set.univ = 1 := fun r => by
        show (bernoulliMeasure true false (clampUnit r)) Set.univ = 1; exact measure_univ
      simp_rw [Set.preimage_univ, h1, lintegral_one]
      exact (hprob i).measure_univ⟩
  set μ : Fin N → unitInterval := fun i => clampUnit (armMean (ν i))
  have hmp : Measure.map (forgetRaw (N := N) (T := T)) (genMeasure T ν hprob) = tsMeasure N T T μ := by
    unfold forgetRaw genMeasure tsMeasure rewardTapeMeasure
    have hf1 : Measurable (fun ω : Fin N → Fin T → ℝ × Bool => fun i m => (ω i m).2) :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun m =>
        measurable_snd.comp ((measurable_pi_apply m).comp (measurable_pi_apply i))
    change Measure.map (Prod.map (fun ω i m => (ω i m).2) id)
      ((Measure.pi fun i => Measure.pi fun _ : Fin T => genStepMeasure (ν i)).prod (betaTapeMeasure N T)) = _
    rw [← Measure.map_prod_map _ _ hf1 measurable_id, Measure.map_id]
    congr 1
    have hinner : ∀ i : Fin N,
        Measure.map (fun w : Fin T → ℝ × Bool => fun m => (w m).2)
          (Measure.pi fun _ : Fin T => genStepMeasure (ν i)) =
        Measure.pi fun _ : Fin T => bernoulliMeasure true false (μ i) := fun i => by
      have h := measure_map_pi_univ (fun _ : Fin T => genStepMeasure (ν i))
        (fun _ => (Prod.snd : ℝ × Bool → Bool)) (fun _ => measurable_snd)
      simp_rw [genStepMeasure_map_snd (hsupp i)] at h
      exact h
    have houter : Measure.map (fun ω : Fin N → Fin T → ℝ × Bool => fun i m => (ω i m).2)
        (Measure.pi fun i => Measure.pi fun _ : Fin T => genStepMeasure (ν i)) =
        Measure.pi fun i => Measure.map (fun w : Fin T → ℝ × Bool => fun m => (w m).2)
          (Measure.pi fun _ : Fin T => genStepMeasure (ν i)) :=
      measure_map_pi_univ
        (fun i => Measure.pi fun _ : Fin T => genStepMeasure (ν i))
        (fun _ (w : Fin T → ℝ × Bool) (m : Fin T) => (w m).2)
        (fun _ => measurable_pi_iff.mpr fun m => measurable_snd.comp (measurable_pi_apply m))
    rw [houter]; simp_rw [hinner]
  unfold genRegretExp tsRegretExp
  rw [← hmp]
  have hmeas_reg : Measurable (tsRegret (T := T) hN μ) := by
    unfold tsRegret
    exact Finset.measurable_sum _ fun t _ =>
      measurable_const.sub ((measurable_from_top (f := fun a : Fin N => (μ a : ℝ))).comp (measurable_tsArmAt hN le_rfl t))
  have hforget_meas : Measurable (forgetRaw (N := N) (T := T)) := by
    unfold forgetRaw; exact Measurable.prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun m =>
        measurable_snd.comp ((measurable_pi_apply m).comp ((measurable_pi_apply i).comp measurable_fst)))
      measurable_snd
  exact (integral_map hforget_meas.aemeasurable hmeas_reg.aestronglyMeasurable).symm

-- === MODULE: M07_Part.lean ===
-- Helper: expected regret decomposition R(T) = ∑_{a ≠ 0} Δ_a E[k_a(T)]
private lemma tsRegretExp_eq_sum_plays {N T : ℕ} (hN : 0 < N) (μ : Fin N → unitInterval) :
    tsRegretExp hN μ T =
      ∑ a ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N),
        ((μ ⟨0, hN⟩ : ℝ) - (μ a : ℝ)) *
          ∫ ω, (tsPlaysAt hN le_rfl ω a T : ℝ) ∂(tsMeasure N T T μ) := by
  have hrew : ∀ ω : tsSpace N T T, tsRegret hN μ ω =
      ∑ a ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N),
        ((μ ⟨0, hN⟩ : ℝ) - (μ a : ℝ)) * (tsPlaysAt hN le_rfl ω a T : ℝ) := by
    intro ω
    unfold tsRegret
    have hsum : ∑ t : Fin T, ((μ ⟨0, hN⟩ : ℝ) - (μ (tsArmAt hN le_rfl ω t) : ℝ)) =
        ∑ a : Fin N, ∑ t ∈ Finset.univ.filter (fun t => tsArmAt hN le_rfl ω t = a),
          ((μ ⟨0, hN⟩ : ℝ) - (μ a : ℝ)) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := tsArmAt hN le_rfl ω) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun t ht => ?_
      rw [(Finset.mem_filter.mp ht).2]
    rw [hsum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hN⟩)]
    simp only [sub_self, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul, tsPlaysAt_T_eq_card, mul_comm]
  unfold tsRegretExp; simp_rw [hrew]
  rw [integral_finsetSum (f := fun a ω => ((μ ⟨0, hN⟩ : ℝ) - (μ a : ℝ)) * (tsPlaysAt hN le_rfl ω a T : ℝ)) _ fun a _ =>
    Integrable.of_bound
      (((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt hN le_rfl a T)).const_mul
        ((μ ⟨0, hN⟩ : ℝ) - (μ a : ℝ))).aestronglyMeasurable
      ((T : ℝ)) (ae_of_all _ fun ω => by
        rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        have h1 : |(μ ⟨0, hN⟩ : ℝ) - (μ a : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨by linarith [(μ ⟨0, hN⟩).2.1, (μ a).2.2], by linarith [(μ ⟨0, hN⟩).2.2, (μ a).2.1]⟩
        have h2 : (tsPlaysAt hN le_rfl ω a T : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast tsPlaysAt_le hN le_rfl ω a T le_rfl
        calc |(μ ⟨0, hN⟩ : ℝ) - (μ a : ℝ)| * (tsPlaysAt hN le_rfl ω a T : ℝ)
            ≤ 1 * (T : ℝ) := mul_le_mul h1 h2 (Nat.cast_nonneg _) zero_le_one
          _ = (T : ℝ) := one_mul _)]
  exact Finset.sum_congr rfl fun a _ => integral_const_mul _ _

-- Helper: elementary KL/geometric series inequalities
private lemma inv_one_sub_exp_neg_le {D : ℝ} (hD : 0 < D) :
    1 / (1 - Real.exp (-D)) ≤ 2 / min D 1 := by
  by_cases h1 : 1 ≤ D
  · rw [min_eq_right h1, div_one]
    have he : Real.exp (-D) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    rw [div_le_iff₀ (by linarith)]; linarith
  · rw [min_eq_left (le_of_not_ge h1)]
    have he : Real.exp (-D) ≤ 1 - D / 2 := by
      have hd : ∀ x ∈ Set.Icc (0 : ℝ) D,
          HasDerivAt (fun u : ℝ => (1 - u / 2) * Real.exp u) ((1 / 2 - x / 2) * Real.exp x) x := by
        intro x _
        have h1' : HasDerivAt (fun u : ℝ => 1 - u / 2) (-(1 / 2)) x :=
          (((hasDerivAt_id x).div_const 2).const_sub (1 : ℝ)).congr_deriv (by ring)
        exact (h1'.mul (Real.hasDerivAt_exp x)).congr_deriv (by ring)
      have hmono : MonotoneOn (fun u : ℝ => (1 - u / 2) * Real.exp u) (Set.Icc 0 D) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 D)
          (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
          (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hd x (interior_subset hx)).deriv]
            exact mul_nonneg (by linarith [(interior_subset hx).2]) (le_of_lt (Real.exp_pos x)))
      have h0 := hmono (Set.left_mem_Icc.mpr (le_of_lt hD))
        (Set.right_mem_Icc.mpr (le_of_lt hD)) (le_of_lt hD)
      simp only [zero_div, sub_zero, Real.exp_zero, mul_one] at h0
      have := mul_le_mul_of_nonneg_right h0 (le_of_lt (Real.exp_pos (-D)))
      rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this
      exact this
    rw [div_le_div_iff₀ (by linarith) hD]; linarith

private lemma sum_exp_neg_le {D : ℝ} (hD : 0 < D) (n : ℕ) :
    ∑ j ∈ Finset.range n, Real.exp (-D * (j : ℝ)) ≤ 2 / min D 1 := by
  have hr0 : 0 ≤ Real.exp (-D) := le_of_lt (Real.exp_pos _)
  have hr1 : Real.exp (-D) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : ∑ j ∈ Finset.range n, Real.exp (-D * (j : ℝ)) =
      (1 - (Real.exp (-D)) ^ n) / (1 - Real.exp (-D)) := by
    have : ∀ j : ℕ, Real.exp (-D * (j : ℝ)) = (Real.exp (-D)) ^ j := fun j => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hne1 : 1 - Real.exp (-D) ≠ 0 := by linarith
    have hne2 : Real.exp (-D) - 1 ≠ 0 := by linarith
    simp_rw [this]; rw [geom_sum_eq (ne_of_lt hr1)]; field_simp [hne1, hne2]; ring
  rw [hgeom]
  calc (1 - (Real.exp (-D)) ^ n) / (1 - Real.exp (-D))
      ≤ 1 / (1 - Real.exp (-D)) := div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg hr0 n)) (by linarith)
    _ ≤ 2 / min D 1 := inv_one_sub_exp_neg_le hD

-- Clean helper: prove the exact universal bound for smalls + mids + larges for ALL j!
private lemma avgGeomTruncExp_uniform_small {T : ℕ} (hT : 1 ≤ T)
    {μ₁ y : ℝ} (hy0 : 0 < y) (hyμ : y < μ₁) (hμ1 : μ₁ < 1) (j : ℕ) :
    avgGeomTruncExp j μ₁ y T ≤ 1 + 2 / (1 - y) + μ₁ / (μ₁ - y) * Real.exp (-bernoulliKL y μ₁ * (j : ℝ)) := by
  have hμ0 : 0 < μ₁ := lt_trans hy0 hyμ
  have hy1 : y < 1 := lt_trans hyμ hμ1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hstep1 : avgGeomTruncExp j μ₁ y T ≤
      (∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) - 1 := by
    unfold avgGeomTruncExp
    calc _ ≤ ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s * (1 / binomCDF (j + 1) y (s : ℝ) - 1) :=
          Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left
            (geomTrialsTruncExp_le_inv_sub_one (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
              (le_of_lt hy0) hy1 T) (binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s)
      _ = (∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) - 1 := by
          simp_rw [mul_sub, mul_one, mul_one_div]; rw [Finset.sum_sub_distrib, binomPMF_sum_eq_one]
  have hpart : ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ) =
      (∑ s ∈ (Finset.range (j + 1)).filter (fun s => s ≤ Nat.floor (y * (j : ℝ))),
        binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) +
      (∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))),
        binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) +
      (∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s),
        binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) := by
    have ha := Finset.sum_filter_add_sum_filter_not (Finset.range (j + 1))
      (fun s => s ≤ Nat.floor (y * (j : ℝ)))
      (fun s => binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ))
    have hb := Finset.sum_filter_add_sum_filter_not
      ((Finset.range (j + 1)).filter (fun s => ¬ s ≤ Nat.floor (y * (j : ℝ))))
      (fun s => s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)))
      (fun s => binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ))
    simp only [Finset.filter_filter] at hb
    have hf1 : (Finset.range (j + 1)).filter (fun s => ¬ s ≤ Nat.floor (y * (j : ℝ)) ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))) =
        (Finset.range (j + 1)).filter (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))) := by
      ext s; simp only [Finset.mem_filter, not_le]
    have hf2 : (Finset.range (j + 1)).filter (fun s => ¬ s ≤ Nat.floor (y * (j : ℝ)) ∧ ¬ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))) =
        (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s) := by
      ext s; simp only [Finset.mem_filter, not_le, not_lt]
      have hlt : Nat.floor (y * (j : ℝ)) < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) := by
        exact_mod_cast (calc ((Nat.floor (y * (j : ℝ)) : ℕ) : ℝ)
            ≤ y * (j : ℝ) := Nat.floor_le (by positivity)
          _ < y * ((j + 1 : ℕ) : ℝ) := by push_cast; nlinarith
          _ ≤ ((Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) : ℕ) : ℝ) := Nat.le_ceil _)
      exact and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le hlt h, h⟩⟩
    rw [hf1, hf2] at hb; linarith
  have hb1 := smalls_ratio_sum_le hy0 hyμ hμ1 j
  have hb2 : (∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))),
      binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) ≤ 2 / (1 - y) := by
    have hcard : ((Finset.range (j + 1)).filter (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)))).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      simp only [Finset.mem_filter] at ha hb
      have hgap : Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ Nat.floor (y * (j : ℝ)) + 2 :=
        Nat.ceil_le.mpr (by push_cast; linarith [Nat.lt_floor_add_one (y * (j : ℝ))])
      omega
    calc _ ≤ ∑ _s ∈ (Finset.range (j + 1)).filter (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ))),
            (2 / (1 - y)) := Finset.sum_le_sum fun s hs => by
          simp only [Finset.mem_filter, Finset.mem_range] at hs
          have hceil : Nat.ceil ((j : ℝ) * y) ≤ s := by
            have h2 : Nat.ceil (y * (j : ℝ)) ≤ Nat.floor (y * (j : ℝ)) + 1 :=
              Nat.ceil_le.mpr (by push_cast; linarith [Nat.lt_floor_add_one (y * (j : ℝ))])
            rw [mul_comm]; omega
          have hhalf := binomCDF_ge_half_of_ceil_le j (le_of_lt hy0) (le_of_lt hy1) hceil
          have hlb : (1 - y) / 2 ≤ binomCDF (j + 1) y (s : ℝ) := by
            linarith [binomCDF_succ_ge j (le_of_lt hy0) (le_of_lt hy1) (s : ℝ),
                      mul_le_mul_of_nonneg_left hhalf (le_of_lt h1y)]
          have hp1 : binomPMF j μ₁ s ≤ 1 :=
            (Finset.single_le_sum (fun k _ => binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) k)
              (Finset.mem_range.mpr hs.1)).trans_eq (binomPMF_sum_eq_one j μ₁)
          calc binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)
              ≤ 1 / ((1 - y) / 2) := div_le_div₀ zero_le_one hp1 (by positivity) hlb
            _ = 2 / (1 - y) := by field_simp
      _ = (((Finset.range (j + 1)).filter (fun s => Nat.floor (y * (j : ℝ)) < s ∧ s < Nat.ceil (y * ((j + 1 : ℕ) : ℝ)))).card : ℝ) * (2 / (1 - y)) := by simp
      _ ≤ 1 * (2 / (1 - y)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = 2 / (1 - y) := one_mul _
  have hb3 : (∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s),
      binomPMF j μ₁ s / binomCDF (j + 1) y (s : ℝ)) ≤ 2 := by
    calc _ ≤ ∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s),
            2 * binomPMF j μ₁ s := Finset.sum_le_sum fun s hs => by
          have hc := (Finset.mem_filter.mp hs).2
          have hhalf := binomCDF_ge_half_of_ceil_le (j + 1) (le_of_lt hy0) (le_of_lt hy1) (s := s)
            (by rwa [show ((j + 1 : ℕ) : ℝ) * y = y * ((j + 1 : ℕ) : ℝ) by ring])
          have hpos_cdf : 0 < binomCDF (j + 1) y (s : ℝ) :=
            lt_of_lt_of_le (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num) hhalf
          rw [div_le_iff₀ hpos_cdf]
          calc binomPMF j μ₁ s = 2 * binomPMF j μ₁ s * ((1 : ℝ) / 2) := by ring
            _ ≤ 2 * binomPMF j μ₁ s * binomCDF (j + 1) y (s : ℝ) :=
              mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by norm_num) (binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s))
      _ = 2 * ∑ s ∈ (Finset.range (j + 1)).filter (fun s => Nat.ceil (y * ((j + 1 : ℕ) : ℝ)) ≤ s), binomPMF j μ₁ s := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ s ∈ Finset.range (j + 1), binomPMF j μ₁ s :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun s _ _ => binomPMF_nonneg j (le_of_lt hμ0) (le_of_lt hμ1) s) (by norm_num)
      _ = 2 := by rw [binomPMF_sum_eq_one, mul_one]
  linarith

private lemma sum_avgGeomTruncExp_all_le {T : ℕ} (hT : 1 ≤ T)
    {μ₁ y : ℝ} (hy0 : 0 < y) (hyμ : y < μ₁) (hμ1 : μ₁ ≤ 1) :
    let Δ' := μ₁ - y
    ∑ j ∈ Finset.range T, avgGeomTruncExp j μ₁ y T ≤
      (4 * Real.log (T : ℝ) / Δ' ^ 2 + 1) * (1 + 2 / Δ') + 3 / Δ' ^ 3 + 16 := by
  intro Δ'
  have hΔ' : 0 < Δ' := sub_pos.mpr hyμ
  have hy1 : y < 1 := lt_of_lt_of_le hyμ hμ1
  have h1y : Δ' ≤ 1 - y := by dsimp [Δ']; linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have h2y : 2 / (1 - y) ≤ 2 / Δ' := div_le_div_of_nonneg_left (by norm_num) hΔ' h1y
  set J := Nat.ceil (4 * Real.log (T : ℝ) / Δ' ^ 2)
  have hJ_le : (J : ℝ) ≤ 4 * Real.log (T : ℝ) / Δ' ^ 2 + 1 := by
    have hlog : 0 ≤ 4 * Real.log (T : ℝ) / Δ' ^ 2 := by
      have : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast hT)
      positivity
    exact le_of_lt (Nat.ceil_lt_add_one hlog)
  by_cases hμlt : μ₁ < 1
  · have hDpos : 0 < bernoulliKL y μ₁ := bernoulliKL_pos hy0 hyμ hμlt
    have hDpin : 2 * Δ' ^ 2 ≤ bernoulliKL y μ₁ := bernoulliKL_ge_pinsker hy0 hyμ hμlt
    have hsplit : ∑ j ∈ Finset.range T, avgGeomTruncExp j μ₁ y T =
        (∑ j ∈ (Finset.range T).filter (· < J), avgGeomTruncExp j μ₁ y T) +
        (∑ j ∈ (Finset.range T).filter (fun j => ¬ j < J), avgGeomTruncExp j μ₁ y T) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have hpart1 : (∑ j ∈ (Finset.range T).filter (· < J), avgGeomTruncExp j μ₁ y T) ≤
        (J : ℝ) * (1 + 2 / Δ') + 3 / Δ' ^ 3 := by
      calc _ ≤ ∑ j ∈ (Finset.range T).filter (· < J),
              (1 + 2 / Δ' + μ₁ / Δ' * Real.exp (-bernoulliKL y μ₁ * (j : ℝ))) :=
            Finset.sum_le_sum fun j _ => (avgGeomTruncExp_uniform_small hT hy0 hyμ hμlt j).trans (by linarith)
        _ = (∑ _j ∈ (Finset.range T).filter (· < J), (1 + 2 / Δ')) +
            μ₁ / Δ' * ∑ j ∈ (Finset.range T).filter (· < J), Real.exp (-bernoulliKL y μ₁ * (j : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ ≤ (J : ℝ) * (1 + 2 / Δ') + (1 / Δ') * (2 / min (bernoulliKL y μ₁) 1) := by
            refine add_le_add ?_ ?_
            · rw [Finset.sum_const, nsmul_eq_mul]
              have hc : ((Finset.range T).filter (· < J)).card ≤ J :=
                (Finset.card_le_card fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq
                  (Finset.card_range J)
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
            · have hsum_le : ∑ j ∈ (Finset.range T).filter (· < J), Real.exp (-bernoulliKL y μ₁ * (j : ℝ)) ≤
                  2 / min (bernoulliKL y μ₁) 1 :=
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => le_of_lt (Real.exp_pos _)).trans (sum_exp_neg_le hDpos T)
              exact mul_le_mul (div_le_div_of_nonneg_right (le_of_lt hμlt) (le_of_lt hΔ')) hsum_le
                (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
        _ ≤ (J : ℝ) * (1 + 2 / Δ') + 3 / Δ' ^ 3 := by
            have hΔ1 : Δ' ≤ 1 := by dsimp [Δ']; linarith
            have hdiv : 2 / min (bernoulliKL y μ₁) 1 ≤ 3 / Δ' ^ 2 := by
              by_cases hD1 : bernoulliKL y μ₁ ≤ 1
              · rw [min_eq_left hD1]
                have h1 : 2 / bernoulliKL y μ₁ ≤ 1 / Δ' ^ 2 := by
                  rw [div_le_div_iff₀ hDpos (by positivity)]; linarith
                have hsum : 1 / Δ' ^ 2 + 2 / Δ' ^ 2 = 3 / Δ' ^ 2 := by ring
                linarith [show 0 < 2 / Δ' ^ 2 by positivity]
              · rw [min_eq_right (le_of_not_ge hD1), div_one]
                have : 2 ≤ 2 / Δ' ^ 2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
                have hsum : 2 / Δ' ^ 2 + 1 / Δ' ^ 2 = 3 / Δ' ^ 2 := by ring
                linarith [show 0 < 1 / Δ' ^ 2 by positivity]
            nlinarith [mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 1 / Δ' by positivity),
                       show (1 / Δ') * (3 / Δ' ^ 2) = 3 / Δ' ^ 3 by ring]
    have hpart2 : (∑ j ∈ (Finset.range T).filter (fun j => ¬ j < J), avgGeomTruncExp j μ₁ y T) ≤ 16 := by
      calc _ ≤ ∑ _j ∈ (Finset.range T).filter (fun j => ¬ j < J), (16 / (T : ℝ)) :=
            Finset.sum_le_sum fun j hj => by
              have hge : J ≤ j := not_lt.mp (Finset.mem_filter.mp hj).2
              exact (aux_proof_5 T hT μ₁ y hy0 hyμ hμlt j).2.2
                ((Nat.le_ceil _).trans (Nat.cast_le.mpr hge))
        _ = (((Finset.range T).filter (fun j => ¬ j < J)).card : ℝ) * (16 / (T : ℝ)) := by simp
        _ ≤ (T : ℝ) * (16 / (T : ℝ)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le (Finset.range T) _).trans_eq (Finset.card_range T))
            (by positivity)
        _ = 16 := by field_simp
    calc _ ≤ (J : ℝ) * (1 + 2 / Δ') + 3 / Δ' ^ 3 + 16 := add_le_add hpart1 hpart2
      _ ≤ (4 * Real.log (T : ℝ) / Δ' ^ 2 + 1) * (1 + 2 / Δ') + 3 / Δ' ^ 3 + 16 := by
          have hm : (J : ℝ) * (1 + 2 / Δ') ≤ (4 * Real.log (T : ℝ) / Δ' ^ 2 + 1) * (1 + 2 / Δ') :=
            mul_le_mul_of_nonneg_right hJ_le (by positivity)
          linarith
  · -- μ₁ = 1: exact geometric bound y^(j+1) / (1 - y)
    have hμeq : μ₁ = 1 := le_antisymm hμ1 (not_lt.mp hμlt)
    subst hμeq
    have hterm : ∀ j : ℕ, avgGeomTruncExp j 1 y T ≤ (1 / Δ') * Real.exp (-Δ' * (j : ℝ)) := by
      intro j
      unfold avgGeomTruncExp
      have heq : ∑ s ∈ Finset.range (j + 1), binomPMF j 1 s * geomTrialsTruncExp j s y T =
          geomTrialsTruncExp j j y T := by
        rw [Finset.sum_eq_single j]
        · rw [binomPMF_one_prob j j le_rfl]; simp
        · intro s hs hne
          rw [binomPMF_one_prob j s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), if_neg hne, zero_mul]
        · intro h; simp at h
      rw [heq]
      have h1 := geomTrialsTruncExp_le_inv_sub_one (j := j) (s := j) le_rfl (le_of_lt hy0) hy1 T
      have hcdf : binomCDF (j + 1) y (j : ℝ) = 1 - y ^ (j + 1) := by
        have ht := one_sub_binomCDF_nat_eq_tailGe (j + 1) y j
        have htail : binomTailGe (j + 1) y (j + 1) = y ^ (j + 1) := by
          unfold binomTailGe
          have hf : (Finset.range (j + 2)).filter (fun k => j + 1 ≤ k) = {j + 1} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
          rw [hf, Finset.sum_singleton]; unfold binomPMF; simp
        linarith
      rw [hcdf] at h1
      have hpow_le : y ^ (j + 1) ≤ Real.exp (-Δ' * (j : ℝ)) := by
        have h1' : y ≤ Real.exp (-Δ') := by
          have := Real.add_one_le_exp (-Δ'); dsimp [Δ'] at *; linarith
        calc y ^ (j + 1) ≤ y ^ j := by
              rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hy0) j) (le_of_lt hy1)
          _ ≤ (Real.exp (-Δ')) ^ j := pow_le_pow_left₀ (le_of_lt hy0) h1' j
          _ = Real.exp (-Δ' * (j : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hden : Δ' ≤ 1 - y ^ (j + 1) := by
        have := pow_le_pow_of_le_one (le_of_lt hy0) (le_of_lt hy1) (show 1 ≤ j + 1 by omega)
        simp only [pow_one] at this; dsimp [Δ']; linarith
      calc geomTrialsTruncExp j j y T
          ≤ 1 / (1 - y ^ (j + 1)) - 1 := h1
        _ = y ^ (j + 1) / (1 - y ^ (j + 1)) := by
            have hne : 1 - y ^ (j + 1) ≠ 0 := by linarith
            field_simp [hne]; ring
        _ ≤ Real.exp (-Δ' * (j : ℝ)) / Δ' :=
            div_le_div₀ (le_of_lt (Real.exp_pos _)) hpow_le hΔ' hden
        _ = (1 / Δ') * Real.exp (-Δ' * (j : ℝ)) := by ring
    have hsum : ∑ j ∈ Finset.range T, avgGeomTruncExp j 1 y T ≤ 2 / Δ' ^ 2 := by
      calc _ ≤ (1 / Δ') * ∑ j ∈ Finset.range T, Real.exp (-Δ' * (j : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hterm j
        _ ≤ (1 / Δ') * (2 / min Δ' 1) := mul_le_mul_of_nonneg_left (sum_exp_neg_le hΔ' T) (by positivity)
        _ = 2 / Δ' ^ 2 := by
            rw [min_eq_left (by dsimp [Δ']; linarith)]; ring
    have hlog0 : 0 ≤ 4 * Real.log (T : ℝ) / Δ' ^ 2 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT); positivity
    have h2 : 2 / Δ' ^ 2 ≤ 3 / Δ' ^ 3 + 16 := by
      have hΔ1 : Δ' ≤ 1 := by dsimp [Δ']; linarith
      have h23 : 1 / Δ' ^ 2 ≤ 1 / Δ' ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc 2 / Δ' ^ 2 = 2 * (1 / Δ' ^ 2) := by ring
        _ ≤ 2 * (1 / Δ' ^ 3) := by linarith
        _ ≤ 3 * (1 / Δ' ^ 3) + 16 := by linarith [show 0 < 1 / Δ' ^ 3 by positivity]
        _ = 3 / Δ' ^ 3 + 16 := by ring
    nlinarith [show 0 ≤ 1 + 2 / Δ' by positivity]

-- === MODULE: M08_Part.lean ===
-- Decoupling bound for the two-arm case: E[k_2(T)] <= ceil(L) + sum_j E[min{X_j, T}] + T sum_t P(¬ E_2(t))
private lemma two_arm_plays_le {T : ℕ} (hT : 1 ≤ T)
    (μ : Fin 2 → unitInterval) (hgap : (μ 1 : ℝ) < (μ 0 : ℝ)) :
    let Δ := (μ 0 : ℝ) - (μ 1 : ℝ)
    let y := (μ 1 : ℝ) + Δ / 2
    (∫ ω, (tsPlaysAt (by omega) le_rfl ω 1 T : ℝ) ∂(tsMeasure 2 T T μ)) ≤
      (Nat.ceil (tsThreshold T Δ) : ℝ) +
      (∑ j ∈ Finset.range T, avgGeomTruncExp j (μ 0 : ℝ) y T) +
      (T : ℝ) * ∑ t : Fin T, (tsMeasure 2 T T μ).real (tsEventE2 μ t)ᶜ := by
  intro Δ y
  classical
  let P := tsMeasure 2 T T μ
  set L := Nat.ceil (tsThreshold T Δ)
  let inSatNo0 : ℕ → Fin T → tsSpace 2 T T → Prop := fun j t ω =>
    tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧
    tsArmAt (by omega) le_rfl ω t = 1 ∧
    tsThreshold T Δ ≤ (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ)
  let Yj : ℕ → tsSpace 2 T T → ℕ := fun j ω =>
    letI := Classical.propDecidable
    ((Finset.univ : Finset (Fin T)).filter (fun t => inSatNo0 j t ω)).card
  have hdet : ∀ ω : tsSpace 2 T T,
      tsPlaysAt (by omega) le_rfl ω 1 T ≤
        L + ∑ j ∈ Finset.range T, Yj j ω := by
    intro ω
    classical
    rw [tsPlaysAt_T_eq_card]
    have hsplit := (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin T)).filter (fun t => tsArmAt (by omega) le_rfl ω t = 1))
      (p := fun t => (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ) < tsThreshold T Δ)).symm
    rw [hsplit]
    have hpart1 : (((Finset.univ : Finset (Fin T)).filter (fun t => tsArmAt (by omega) le_rfl ω t = 1)).filter
        (fun t => (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ) < tsThreshold T Δ)).card ≤ L := by
      let S1 := ((Finset.univ : Finset (Fin T)).filter (fun t => tsArmAt (by omega) le_rfl ω t = 1)).filter
        (fun t => (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ) < tsThreshold T Δ)
      have hinj : Set.InjOn (fun t : Fin T => tsPlaysAt (by omega) le_rfl ω 1 t.val) (S1 : Set (Fin T)) := by
        intro t₁ ht₁ t₂ ht₂ heq
        by_contra hne
        have hlt_or : t₁.val < t₂.val ∨ t₂.val < t₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
        have haux : ∀ u v : Fin T, u ∈ S1 → v ∈ S1 → u.val < v.val →
            tsPlaysAt (by omega) le_rfl ω 1 u.val < tsPlaysAt (by omega) le_rfl ω 1 v.val := by
          intro u v hu _ huv
          have h1 : tsArmAt (by omega) le_rfl ω u = 1 :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hs := tsPlaysAt_step (by omega) le_rfl ω 1 u
          rw [if_pos h1] at hs
          have hm := tsPlaysAt_mono (by omega) le_rfl ω 1 (show u.val + 1 ≤ v.val by omega)
          omega
        rcases hlt_or with h | h
        · exact (ne_of_lt (haux t₁ t₂ ht₁ ht₂ h)) heq
        · exact (ne_of_gt (haux t₂ t₁ ht₂ ht₁ h)) heq
      have hmaps : S1.image (fun t : Fin T => tsPlaysAt (by omega) le_rfl ω 1 t.val) ⊆ Finset.range L := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
        have hlt := (Finset.mem_filter.mp ht).2
        refine Finset.mem_range.mpr ?_
        by_contra hc; push_neg at hc
        linarith [(Nat.le_ceil _).trans (Nat.cast_le.mpr hc)]
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hmaps).trans_eq (Finset.card_range L)
    have hpart2 : (((Finset.univ : Finset (Fin T)).filter (fun t => tsArmAt (by omega) le_rfl ω t = 1)).filter
        (fun t => ¬ (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ) < tsThreshold T Δ)).card ≤
        ∑ j ∈ Finset.range T, Yj j ω := by
      have heq_bi : (((Finset.univ : Finset (Fin T)).filter (fun t => tsArmAt (by omega) le_rfl ω t = 1)).filter
          (fun t => ¬ (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ) < tsThreshold T Δ)) ⊆
          (Finset.range T).biUnion (fun j => Finset.univ.filter (fun t => inSatNo0 j t ω)) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ht
        refine Finset.mem_biUnion.mpr ⟨tsPlaysAt (by omega) le_rfl ω 0 t.val, ?_, ?_⟩
        · exact Finset.mem_range.mpr ((tsPlaysAt_le (by omega) le_rfl ω 0 t.val (le_of_lt t.isLt)).trans_lt t.isLt)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ht.1, ht.2⟩
      refine (Finset.card_le_card heq_bi).trans (Finset.card_biUnion_le.trans_eq ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold Yj; congr 1; ext t; simp
    exact add_le_add hpart1 hpart2
  have hYj_bound : ∀ j ∈ Finset.range T,
      letI := Classical.propDecidable
      (∫ ω, (Yj j ω : ℝ) ∂P) ≤
        avgGeomTruncExp j (μ 0 : ℝ) y T +
        (T : ℝ) * ∫ ω, ∑ t ∈ Finset.univ.filter (fun t => tsPlaysAt (by omega) le_rfl ω 0 t.val = j),
          (if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) ∂P := by
    intro j hj
    have hjT : j < T := Finset.mem_range.mp hj
    classical
    let badJ : Set (tsSpace 2 T T) :=
      {ω | ∃ t : Fin T, tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ}
    have hmeasE2 : ∀ t : Fin T, MeasurableSet (tsEventE2 μ t)ᶜ := fun t => by
      unfold tsEventE2
      exact ((measurableSet_le (measurable_tsThetaAt (by omega) le_rfl 1 t) measurable_const).union
        (measurableSet_lt ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val))
          measurable_const)).compl
    have hbadJ_meas : MeasurableSet badJ := by
      have : badJ = ⋃ t : Fin T,
          ((fun ω : tsSpace 2 T T => tsPlaysAt (by omega) le_rfl ω 0 t.val) ⁻¹' {j}) ∩ (tsEventE2 μ t)ᶜ := by
        ext ω; simp [badJ]
      rw [this]
      exact MeasurableSet.iUnion fun t =>
        (measurable_tsPlaysAt (by omega) le_rfl 0 t.val (measurableSet_singleton j)).inter (hmeasE2 t)
    -- Bound Yj(ω) <= Yj_good(ω) + T * 1_{badJ}(ω)
    let YjGood : tsSpace 2 T T → ℕ := fun ω =>
      if ω ∈ badJ then 0 else Yj j ω
    have hpw : ∀ ω : tsSpace 2 T T,
        (Yj j ω : ℝ) ≤ (YjGood ω : ℝ) +
          (T : ℝ) * ∑ t : Fin T,
            (if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) := by
      intro ω
      by_cases hb : ω ∈ badJ
      · simp only [YjGood, if_pos hb, Nat.cast_zero, zero_add]
        rcases hb with ⟨t₀, ht₀, hE₀⟩
        have hsum1 : (1 : ℝ) ≤ ∑ t : Fin T,
            (if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) :=
          (show (1 : ℝ) = if tsPlaysAt (by omega) le_rfl ω 0 t₀.val = j ∧ ω ∈ (tsEventE2 μ t₀)ᶜ then 1 else 0
            by rw [if_pos ⟨ht₀, hE₀⟩]).trans_le
            (Finset.single_le_sum (f := fun t : Fin T =>
              if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_univ t₀))
        have hYle : (Yj j ω : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
        nlinarith
      · simp only [YjGood, if_neg hb]
        have : 0 ≤ (T : ℝ) * ∑ t : Fin T,
            (if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) :=
          mul_nonneg (Nat.cast_nonneg T) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
        linarith
    have hgood_bound : (∫ ω, (YjGood ω : ℝ) ∂P) ≤ avgGeomTruncExp j (μ 0 : ℝ) y T := by
      -- Partition by s = s(j) in 0..j; on each slice use ts_beta_suffix_indep at first step inSatNo0!
      have hpart : (Set.univ : Set (tsSpace 2 T T)) =
          ⋃ s ∈ Finset.range (j + 1), {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} := by
        ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, true_iff]
        refine ⟨tsSuccFirst (by omega) (le_of_lt hjT) ω, ?_, rfl⟩
        unfold tsSuccFirst
        calc _ ≤ ∑ _m ∈ Finset.range j, (1 : ℕ) :=
              Finset.sum_le_sum fun m _ => show (if hm : m < j then (if ω.1 0 ⟨m, by omega⟩ then 1 else 0) else 0) ≤ 1 by
                split_ifs <;> omega
          _ = j := by simp
          _ < j + 1 := Nat.lt_succ_self j
      have hslice : ∀ s ∈ Finset.range (j + 1),
          (∫ ω in {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s}, (YjGood ω : ℝ) ∂P) ≤
            binomPMF j (μ 0 : ℝ) s * geomTrialsTruncExp j s y T := by
        intro s hs
        have hsj : s ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        let S := tsSuccFirst (N := 2) (T := T) (M := T) (j := j) (by decide) (le_of_lt hjT)
        have hS_meas : MeasurableSet {ω : tsSpace 2 T T | S ω = s} :=
          measurable_tsSuccFirst (by omega) (le_of_lt hjT) (measurableSet_singleton s)
        have htail : ∀ m ∈ Finset.range T,
            P.real ({ω | S ω = s} ∩ {ω | m < YjGood ω}) ≤
              binomPMF j (μ 0 : ℝ) s * (betaCDF (s + 1) (j - s + 1) y) ^ (m + 1) := by
          intro m _
          let pre : Fin T → Set (tsSpace 2 T T) := fun t₁ =>
            {ω | S ω = s ∧
                 tsPlaysAt (by omega) le_rfl ω 0 t₁.val = j ∧
                 tsThreshold T Δ ≤ (tsPlaysAt (by omega) le_rfl ω 1 t₁.val : ℝ) ∧
                 ∀ t : Fin T, t.val < t₁.val → ¬ (tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧
                   tsThreshold T Δ ≤ (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ))}
          have hpre_meas : ∀ t₁ : Fin T, MeasurableSet (pre t₁) := fun t₁ => by
            rw [show pre t₁ = {ω | S ω = s} ∩
              ({ω | tsPlaysAt (by omega) le_rfl ω 0 t₁.val = j} ∩
                ({ω | tsThreshold T Δ ≤ (tsPlaysAt (by omega) le_rfl ω 1 t₁.val : ℝ)} ∩
                  ⋂ t : Fin T, {ω | t.val < t₁.val → ¬ (tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧
                    tsThreshold T Δ ≤ (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ))})) by
              ext ω; simp [pre]]
            exact hS_meas.inter
              ((measurable_tsPlaysAt (N := 2) (by decide) le_rfl 0 t₁.val (measurableSet_singleton j)).inter
                ((measurableSet_le measurable_const
                    ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t₁.val))).inter
                  (MeasurableSet.iInter fun (t : Fin T) => by
                    by_cases ht : t.val < t₁.val
                    · simp only [ht, forall_true_left]
                      exact ((measurable_tsPlaysAt (N := 2) (by decide) le_rfl 0 t.val (measurableSet_singleton j)).inter
                        (measurableSet_le measurable_const
                          ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val)))).compl
                    · simp [ht])))
          have hpre_disj : ((Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T) : Set (Fin T)).PairwiseDisjoint pre := by
            intro t₁ _ t₂ _ hne
            have haux : ∀ u v : Fin T, u.val < v.val → Disjoint (pre u) (pre v) := by
              intro u v huv; rw [Set.disjoint_left]; intro ω hu hv
              exact hv.2.2.2 u huv ⟨hu.2.1, hu.2.2.1⟩
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
            · exact haux t₁ t₂ h
            · exact (haux t₂ t₁ h).symm
          have hpre_dep : ∀ t₁ : Fin T, ∀ ω ω' : tsSpace 2 T T, ω.1 = ω'.1 →
              (∀ t : Fin T, t.val < t₁.val → ω.2 t = ω'.2 t) → (ω ∈ pre t₁ ↔ ω' ∈ pre t₁) := by
            intro t₁ ω ω' hz hu
            have hst : ∀ k ≤ t₁.val, tsStateAt (by omega) le_rfl ω k = tsStateAt (by omega) le_rfl ω' k :=
              fun k hk => tsStateAt_congr_beta (by omega) le_rfl hz k (fun t ht => hu t (by omega))
            simp only [pre, Set.mem_setOf_eq, S, tsSuccFirst, hz, tsPlaysAt, tsSuccAt, tsFailAt, hst t₁.val le_rfl]
            constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, h2, h3, fun t ht => ?_⟩
            · rw [← hst t.val (le_of_lt ht)]; exact h4 t ht
            · rw [hst t.val (le_of_lt ht)]; exact h4 t ht
          have hsub_m : {ω | S ω = s} ∩ {ω | m < YjGood ω} ⊆
              ⋃ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
                pre t₁ ∩ {ω | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
                  ω.2 ⟨t₁.val + r.val, by omega⟩ 0 ⟨s, by omega⟩ ⟨j - s, by omega⟩ ≤ y} := by
            intro ω ⟨hS, hgt⟩
            have hnotbad : ω ∉ badJ := by
              intro hb; simp only [Set.mem_setOf_eq, YjGood, if_pos hb] at hgt
              exact absurd hgt (Nat.not_lt_zero m)
            have hYgt : m < Yj j ω := by simpa [YjGood, hnotbad] using hgt
            let Aset := (Finset.univ : Finset (Fin T)).filter (fun t => inSatNo0 j t ω)
            have hAne : Aset.Nonempty := by
              refine Finset.card_pos.mp ?_
              have heqA : Yj j ω = Aset.card := by unfold Yj; congr 1; ext t; simp [Aset]
              omega
            let Bset := (Finset.univ : Finset (Fin T)).filter (fun t =>
              tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧
              tsThreshold T Δ ≤ (tsPlaysAt (by omega) le_rfl ω 1 t.val : ℝ))
            have hAB : Aset ⊆ Bset := fun t ht =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1, (Finset.mem_filter.mp ht).2.2.2⟩
            have hBne : Bset.Nonempty := hAne.mono hAB
            set t₁ := Bset.min' hBne
            set t₃ := Aset.max' hAne
            have ht₁B := (Finset.mem_filter.mp (Finset.min'_mem Bset hBne)).2
            have ht₃A := (Finset.mem_filter.mp (Finset.max'_mem Aset hAne)).2
            have ht13 : t₁.val ≤ t₃.val := Finset.min'_le Bset t₃ (hAB (Finset.max'_mem Aset hAne))
            have hcard_span : m + 1 ≤ t₃.val - t₁.val + 1 := by
              have hsub : Aset ⊆ Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val) :=
                fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Finset.min'_le Bset t (hAB ht), Finset.le_max' Aset t ht⟩
              have hc := Finset.card_le_card hsub
              have he : (Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val)).card =
                  t₃.val - t₁.val + 1 := by
                have := Finset.card_bij (s := Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val))
                  (t := Finset.Icc t₁.val t₃.val) (fun t _ => t.val)
                  (fun t ht => Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun k hk => ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; have := t₃.isLt; omega⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩)
                rw [this, Nat.card_Icc]; omega
              have heqA : Yj j ω = Aset.card := by unfold Yj; congr 1; ext t; simp [Aset]
              omega
            have ht₁m : t₁.val + m < T := by have := t₃.isLt; omega
            refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht₁m⟩) ⟨?_, ?_⟩
            · refine ⟨hS, ht₁B.1, ht₁B.2, fun t ht hc => ?_⟩
              have := Finset.min'_le Bset t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
              omega
            · intro ht₁m r
              have ht1_le_tr : t₁.val ≤ t₁.val + r.val := Nat.le_add_right _ _
              have htr_lt_T : t₁.val + r.val < T := by have := r.isLt; omega
              have htr_le_t3 : t₁.val + r.val ≤ t₃.val := by have := r.isLt; omega
              set tr : Fin T := ⟨t₁.val + r.val, htr_lt_T⟩
              have htr_p0 : tsPlaysAt (by omega) le_rfl ω 0 tr.val = j := by
                have m1 := tsPlaysAt_mono (by omega) le_rfl ω 0 (show t₁.val ≤ tr.val from ht1_le_tr)
                have m2 := tsPlaysAt_mono (by omega) le_rfl ω 0 (show tr.val ≤ t₃.val from htr_le_t3)
                linarith [ht₁B.1, ht₃A.1]
              have htr_p1 : tsThreshold T Δ ≤ (tsPlaysAt (by omega) le_rfl ω 1 tr.val : ℝ) :=
                ht₁B.2.trans (Nat.cast_le.mpr (tsPlaysAt_mono (by omega) le_rfl ω 1 (show t₁.val ≤ tr.val by omega)))
              have htr_arm1 : tsArmAt (by omega) le_rfl ω tr = 1 := by
                by_contra hne
                have h0 : tsArmAt (by omega) le_rfl ω tr = 0 := by
                  have hlt2 := (tsArmAt (by omega) le_rfl ω tr).isLt
                  have hne1 : (tsArmAt (by omega) le_rfl ω tr).val ≠ 1 := fun h => hne (Fin.ext h)
                  exact Fin.ext (by omega)
                have hs := tsPlaysAt_step (by omega) le_rfl ω 0 tr
                rw [if_pos h0, htr_p0] at hs
                have htr_lt : tr.val < t₃.val := by
                  by_contra hge
                  have heq : tr = t₃ := Fin.ext (by dsimp [tr] at hge ⊢; omega)
                  exact (by rw [heq, ht₃A.2.1]; decide : tsArmAt (by omega) le_rfl ω tr ≠ 0) h0
                have m2 := tsPlaysAt_mono (by omega) le_rfl ω 0 (show tr.val + 1 ≤ t₃.val by omega)
                have h30 := ht₃A.1; rw [hs, h30] at m2; omega
              have hE2 : ω ∈ tsEventE2 μ tr := by
                by_contra hn; exact hnotbad ⟨tr, htr_p0, hn⟩
              have hθ1_le : tsThetaAt (by omega) le_rfl ω 1 tr ≤ y := by
                rcases hE2 with h | h
                · exact h
                · linarith
              have hθ0_le : tsThetaAt (by omega) le_rfl ω 0 tr ≤ tsThetaAt (by omega) le_rfl ω 1 tr := by
                have hmax := argmaxFin_le (by omega) (fun i =>
                  ω.2 tr i ⟨min (tsSuccAt (by omega) le_rfl ω i tr.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                           ⟨min (tsFailAt (by omega) le_rfl ω i tr.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) 0
                change tsThetaAt (by omega) le_rfl ω 0 tr ≤ tsThetaAt (by omega) le_rfl ω (tsArmAt (by omega) le_rfl ω tr) tr at hmax
                rwa [htr_arm1] at hmax
              have hS_eq : tsSuccAt (by omega) le_rfl ω 0 tr.val = s := by
                rw [tsSuccAt_eq_tape_sum (by omega) le_rfl ω 0 tr.val (le_of_lt tr.isLt), htr_p0, ← hS]
                unfold S tsSuccFirst
                exact Finset.sum_congr rfl fun k hk => by
                  have hklt : k < j := Finset.mem_range.mp hk
                  have hkT : k < T := lt_trans hklt hjT
                  simp only [dif_pos hkT, dif_pos hklt]; rfl
              have hF_eq : tsFailAt (by omega) le_rfl ω 0 tr.val = j - s := by
                change tsSuccAt _ _ _ _ _ + tsFailAt _ _ _ _ _ = j at htr_p0; omega
              have hθ0_eq : tsThetaAt (by omega) le_rfl ω 0 tr =
                  ω.2 tr 0 ⟨s, by omega⟩ ⟨j - s, by omega⟩ := by
                unfold tsThetaAt
                have h1 : min (tsSuccAt (by omega) le_rfl ω 0 tr.val) T = s := by
                  rw [hS_eq]; exact Nat.min_eq_left (by omega)
                have h2 : min (tsFailAt (by omega) le_rfl ω 0 tr.val) T = j - s := by
                  rw [hF_eq]; exact Nat.min_eq_left (by omega)
                exact congrArg₂ (ω.2 tr 0) (Fin.ext h1) (Fin.ext h2)
              rw [← hθ0_eq]; linarith [hθ0_le, hθ1_le]
          calc P.real ({ω | S ω = s} ∩ {ω | m < YjGood ω})
              ≤ ∑ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
                  P.real (pre t₁ ∩ {ω | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
                    ω.2 ⟨t₁.val + r.val, by omega⟩ 0 ⟨s, by omega⟩ ⟨j - s, by omega⟩ ≤ y}) :=
                (measureReal_mono hsub_m (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
            _ = P.real (⋃ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T), pre t₁) *
                  (betaCDF (s + 1) (j - s + 1) y) ^ (m + 1) := by
                trans ∑ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
                    P.real (pre t₁) * (betaCDF (s + 1) (j - s + 1) y) ^ (m + 1)
                · refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
                  have htm : t₁.val + m < T := (Finset.mem_filter.mp ht₁).2
                  have hset : {ω : tsSpace 2 T T | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
                      ω.2 ⟨t₁.val + r.val, by omega⟩ 0 ⟨s, by omega⟩ ⟨j - s, by omega⟩ ≤ y} =
                      {ω : tsSpace 2 T T | ∀ r : Fin (m + 1),
                      ω.2 ⟨t₁.val + r.val, by omega⟩ 0 ⟨s, by omega⟩ ⟨j - s, by omega⟩ ≤ y} := by
                    ext ω; simp [htm]
                  rw [hset]
                  exact ts_beta_suffix_indep (by decide) μ t₁.val ⟨s, by omega⟩ ⟨j - s, by omega⟩ m
                    htm y (hpre_meas t₁) (hpre_dep t₁)
                · rw [← Finset.sum_mul, measureReal_biUnion_finset hpre_disj (fun t₁ _ => hpre_meas t₁)]
            _ ≤ P.real {ω | S ω = s} * (betaCDF (s + 1) (j - s + 1) y) ^ (m + 1) := by
                refine mul_le_mul_of_nonneg_right (measureReal_mono ?_ (measure_ne_top P _)) (pow_nonneg (betaCDF_nonneg _ _ _) _)
                intro ω hω; rcases Set.mem_iUnion₂.mp hω with ⟨t₁, _, ht₁⟩; exact ht₁.1
            _ = binomPMF j (μ 0 : ℝ) s * (betaCDF (s + 1) (j - s + 1) y) ^ (m + 1) := by
                congr 1; exact tsSuccFirst_prob_eq (by decide) μ j s (le_of_lt hjT) (le_of_lt hjT)
        have hY_meas : Measurable (fun ω : tsSpace 2 T T => YjGood ω) := by
          have hmY : Measurable (fun ω : tsSpace 2 T T => Yj j ω) := by
            have heq : Yj j = fun ω =>
                ∑ t : Fin T, if inSatNo0 j t ω then 1 else 0 := by
              ext ω; unfold Yj; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
            rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite
              ((measurable_tsPlaysAt (N := 2) (by decide) le_rfl 0 t.val (measurableSet_singleton j)).inter
                ((measurable_tsArmAt (N := 2) (by decide) le_rfl t (measurableSet_singleton 1)).inter
                  (measurableSet_le measurable_const
                    ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val)))))
              measurable_const measurable_const
          exact Measurable.ite hbadJ_meas measurable_const hmY
        have hsum_eq : (∫ ω in {ω | S ω = s}, (YjGood ω : ℝ) ∂P) =
            ∑ m ∈ Finset.range T, P.real ({ω | S ω = s} ∩ {ω | m < YjGood ω}) := by
          have hpw_Y : ∀ ω : tsSpace 2 T T, (YjGood ω : ℝ) =
              ∑ m ∈ Finset.range T, if m < YjGood ω then (1 : ℝ) else 0 := by
            intro ω
            have hle : YjGood ω ≤ T := by
              unfold YjGood; split_ifs
              · exact Nat.zero_le T
              · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
            rw [Finset.sum_boole]
            have hf : (Finset.range T).filter (fun m => m < YjGood ω) = Finset.range (YjGood ω) := by
              ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hf, Finset.card_range]
          simp_rw [hpw_Y]
          rw [integral_finsetSum _ fun m _ =>
            (Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const hY_meas)
              measurable_const measurable_const).aestronglyMeasurable 1
              (ae_of_all _ fun ω => by split_ifs <;> simp)).integrableOn]
          refine Finset.sum_congr rfl fun m _ => ?_
          have : (fun ω => if m < YjGood ω then (1 : ℝ) else 0) =
              ({ω | m < YjGood ω}).indicator (fun _ => (1 : ℝ)) := by ext ω; simp [Set.indicator]
          rw [this, setIntegral_indicator (measurableSet_lt measurable_const hY_meas),
              setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
        rw [hsum_eq]
        calc _ ≤ ∑ m ∈ Finset.range T,
                binomPMF j (μ 0 : ℝ) s * (betaCDF (s + 1) (j - s + 1) y) ^ (m + 1) :=
              Finset.sum_le_sum htail
          _ = binomPMF j (μ 0 : ℝ) s * geomTrialsTruncExp j s y T := (Finset.mul_sum _ _ _).symm
      have hdisjS : ((Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint
          (fun s => {ω : tsSpace 2 T T | tsSuccFirst (by omega) (le_of_lt hjT) ω = s}) :=
        fun s₁ _ s₂ _ hne => Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
      have hmY_nat : Measurable (fun ω : tsSpace 2 T T => Yj j ω) := by
        have heq : Yj j = fun ω =>
            ∑ t : Fin T, if inSatNo0 j t ω then 1 else 0 := by
          ext ω; unfold Yj; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
        rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite
          ((measurable_tsPlaysAt (N := 2) (by decide) le_rfl 0 t.val (measurableSet_singleton j)).inter
            ((measurable_tsArmAt (N := 2) (by decide) le_rfl t (measurableSet_singleton 1)).inter
              (measurableSet_le measurable_const
                ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val)))))
          measurable_const measurable_const
      rw [← setIntegral_univ, hpart, integral_biUnion_finset _
        (fun s _ => measurable_tsSuccFirst (N := 2) (by decide) (le_of_lt hjT) (measurableSet_singleton s)) hdisjS
        (fun s _ => (Integrable.of_bound
          (f := fun ω : tsSpace 2 T T => (YjGood ω : ℝ))
          ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp
            (Measurable.ite hbadJ_meas measurable_const hmY_nat)).aestronglyMeasurable (T : ℝ)
          (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            dsimp only [YjGood]; split_ifs
            · exact Nat.cast_nonneg T
            · exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))).integrableOn)]
      exact Finset.sum_le_sum hslice
    have hmY : Measurable (fun ω : tsSpace 2 T T => (Yj j ω : ℝ)) := by
      refine (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp ?_
      have heq : Yj j = fun ω =>
          ∑ t : Fin T, if inSatNo0 j t ω then 1 else 0 := by
        ext ω; unfold Yj; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
      rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite
        ((measurable_tsPlaysAt (N := 2) (by decide) le_rfl 0 t.val (measurableSet_singleton j)).inter
          ((measurable_tsArmAt (N := 2) (by decide) le_rfl t (measurableSet_singleton 1)).inter
            (measurableSet_le measurable_const
              ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val)))))
        measurable_const measurable_const
    have hint1 : Integrable (fun ω => (YjGood ω : ℝ)) P :=
      Integrable.of_bound
        (f := fun ω : tsSpace 2 T T => (YjGood ω : ℝ))
        ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp
          (Measurable.ite hbadJ_meas measurable_const (by
            have heq : Yj j = fun ω =>
                ∑ t : Fin T, if inSatNo0 j t ω then 1 else 0 := by
              ext ω; unfold Yj; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
              exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
            rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite
              ((measurable_tsPlaysAt (N := 2) (by decide) le_rfl 0 t.val (measurableSet_singleton j)).inter
                ((measurable_tsArmAt (N := 2) (by decide) le_rfl t (measurableSet_singleton 1)).inter
                  (measurableSet_le measurable_const
                    ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val)))))
              measurable_const measurable_const))).aestronglyMeasurable (T : ℝ)
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          dsimp only [YjGood]; split_ifs
          · exact Nat.cast_nonneg T
          · exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
    have hint2 : Integrable (fun ω => ∑ t : Fin T,
        if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) P :=
      Integrable.of_bound (Finset.measurable_sum _ fun t _ =>
        Measurable.ite ((measurable_tsPlaysAt (by omega) le_rfl 0 t.val (measurableSet_singleton j)).inter (hmeasE2 t))
          measurable_const measurable_const).aestronglyMeasurable (T : ℝ)
        (ae_of_all _ fun ω => by
          have hnn : 0 ≤ ∑ t : Fin T,
              if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          rw [Real.norm_of_nonneg hnn]
          exact (Finset.sum_le_sum (g := fun _ : Fin T => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq (by simp))
    have hstep := integral_mono
      (Integrable.of_bound hmY.aestronglyMeasurable (T : ℝ) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)))
      (hint1.add (hint2.const_mul (T : ℝ))) hpw
    have hadd_eq : ∫ x, ((fun ω => (YjGood ω : ℝ)) + fun ω =>
        (T : ℝ) * ∑ t : Fin T, if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) x ∂P =
        (∫ x, (YjGood x : ℝ) ∂P) + (T : ℝ) * ∫ x, (∑ t : Fin T,
          if tsPlaysAt (by omega) le_rfl x 0 t.val = j ∧ x ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) ∂P := by
      change ∫ x, ((YjGood x : ℝ) + (T : ℝ) * _) ∂P = _
      rw [integral_add hint1 (hint2.const_mul _), integral_const_mul]
    rw [hadd_eq] at hstep
    have heq_f : ∀ ω : tsSpace 2 T T,
        (∑ t : Fin T, if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) =
        ∑ t ∈ Finset.univ.filter (fun t => tsPlaysAt (by omega) le_rfl ω 0 t.val = j),
          if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0 := fun ω => by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
    simp_rw [heq_f] at hstep
    exact hstep.trans (add_le_add hgood_bound (by convert le_rfl))
  have hsum_ind : ∑ j ∈ Finset.range T,
      ∫ ω, ∑ t ∈ Finset.univ.filter (fun t => tsPlaysAt (by omega) le_rfl ω 0 t.val = j),
        (if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) ∂P =
      ∑ t : Fin T, P.real (tsEventE2 μ t)ᶜ := by
    have hmeasE2 : ∀ t : Fin T, MeasurableSet (tsEventE2 μ t)ᶜ := fun t => by
      rw [show (tsEventE2 μ t)ᶜ =
        ({ω : tsSpace 2 T T | tsThetaAt (N := 2) (by decide) le_rfl ω 1 t ≤ (μ 1 : ℝ) + ((μ 0 : ℝ) - (μ 1 : ℝ)) / 2} ∪
         {ω : tsSpace 2 T T | (tsPlaysAt (N := 2) (by decide) le_rfl ω 1 t.val : ℝ) < tsThreshold T ((μ 0 : ℝ) - (μ 1 : ℝ))})ᶜ by
        ext ω; simp [tsEventE2]]
      exact ((measurableSet_le (measurable_tsThetaAt (N := 2) (by decide) le_rfl 1 t) measurable_const).union
        (measurableSet_lt ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val))
          measurable_const)).compl
    have hint_j : ∀ j ∈ Finset.range T,
        Integrable (fun ω : tsSpace 2 T T => ∑ t ∈ Finset.univ.filter (fun t => tsPlaysAt (by omega) le_rfl ω 0 t.val = j),
          (if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0)) P := fun j _ => by
      have heqj : (fun ω : tsSpace 2 T T => ∑ t ∈ Finset.univ.filter (fun t => tsPlaysAt (by omega) le_rfl ω 0 t.val = j),
          (if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0)) =
          fun ω => ∑ t : Fin T, if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0 := by
        ext ω; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
      rw [heqj]
      exact Integrable.of_bound (Finset.measurable_sum _ fun t _ =>
        Measurable.ite ((measurable_tsPlaysAt (N := 2) (by decide) le_rfl 0 t.val (measurableSet_singleton j)).inter (hmeasE2 t))
          measurable_const measurable_const).aestronglyMeasurable (T : ℝ)
        (ae_of_all _ fun ω => by
          have hnn : 0 ≤ ∑ t : Fin T,
              if tsPlaysAt (by omega) le_rfl ω 0 t.val = j ∧ ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0 :=
            Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
          rw [Real.norm_of_nonneg hnn]
          exact (Finset.sum_le_sum (g := fun _ : Fin T => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq (by simp))
    rw [← integral_finsetSum (Finset.range T) hint_j]
    have hpw_sum : ∀ ω : tsSpace 2 T T,
        ∑ j ∈ Finset.range T, ∑ t ∈ Finset.univ.filter (fun t => tsPlaysAt (by omega) le_rfl ω 0 t.val = j),
          (if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) =
        ∑ t : Fin T, if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0 := fun ω => by
      rw [Finset.sum_fiberwise_of_maps_to (g := fun t : Fin T => tsPlaysAt (by omega) le_rfl ω 0 t.val)
        (fun t _ => Finset.mem_range.mpr ((tsPlaysAt_le (by omega) le_rfl ω 0 t.val (le_of_lt t.isLt)).trans_lt t.isLt))]
    simp_rw [hpw_sum]
    rw [integral_finsetSum (f := fun t ω => if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) _ fun t _ =>
      Integrable.of_bound (Measurable.ite (hmeasE2 t) measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by split_ifs <;> norm_num)]
    refine Finset.sum_congr rfl fun t _ => ?_
    have : (fun ω : tsSpace 2 T T => if ω ∈ (tsEventE2 μ t)ᶜ then (1 : ℝ) else 0) =
        ((tsEventE2 μ t)ᶜ).indicator (fun _ => (1 : ℝ)) := by ext ω; simp [Set.indicator]
    rw [this, integral_indicator (hmeasE2 t), setIntegral_const, smul_eq_mul, mul_one]
  have hYj_int : ∀ j ∈ Finset.range T, Integrable (fun ω : tsSpace 2 T T => (Yj j ω : ℝ)) P := fun j _ =>
    Integrable.of_bound (f := fun ω : tsSpace 2 T T => (Yj j ω : ℝ))
      ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (by
        classical
        have heq : Yj j = fun ω =>
            ∑ t : Fin T, if inSatNo0 j t ω then 1 else 0 := by
          ext ω; unfold Yj; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
        rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite
          ((measurable_tsPlaysAt (N := 2) (by decide) le_rfl 0 t.val (measurableSet_singleton j)).inter
            ((measurable_tsArmAt (N := 2) (by decide) le_rfl t (measurableSet_singleton 1)).inter
              (measurableSet_le measurable_const
                ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val)))))
          measurable_const measurable_const)).aestronglyMeasurable (T : ℝ)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
  have hint_tot := integral_mono
    (Integrable.of_bound (f := fun ω : tsSpace 2 T T => (tsPlaysAt (by omega) le_rfl ω 1 T : ℝ))
      ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 T)).aestronglyMeasurable
      (T : ℝ) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast tsPlaysAt_le (by omega) le_rfl ω 1 T le_rfl))
    ((integrable_const (μ := P) (L : ℝ)).add (integrable_finsetSum (Finset.range T) hYj_int))
    (fun ω => by change (tsPlaysAt (by omega) le_rfl ω 1 T : ℝ) ≤ (L : ℝ) + ∑ j ∈ Finset.range T, (Yj j ω : ℝ); exact_mod_cast hdet ω)
  simp only [Pi.add_apply] at hint_tot
  rw [integral_add (integrable_const (μ := P) (L : ℝ)) (integrable_finsetSum (Finset.range T) hYj_int),
      integral_const, integral_finsetSum (Finset.range T) hYj_int] at hint_tot
  simp only [probReal_univ, smul_eq_mul, one_mul] at hint_tot
  have hsum_Y : ∑ j ∈ Finset.range T, ∫ ω, (Yj j ω : ℝ) ∂P ≤
      (∑ j ∈ Finset.range T, avgGeomTruncExp j (μ 0 : ℝ) y T) +
      (T : ℝ) * ∑ t : Fin T, P.real (tsEventE2 μ t)ᶜ :=
    (Finset.sum_le_sum hYj_bound).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine congrArg _ (congrArg ((T : ℝ) * ·) ?_)
      refine (Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun ω => ?_)).trans hsum_ind
      refine Finset.sum_congr (by ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
        fun t _ => by by_cases ht : ω ∈ (tsEventE2 μ t)ᶜ <;> simp [ht])
  linarith [hint_tot, hsum_Y]

-- === MODULE: M09_Part.lean ===
-- Exact tight bound for Theorem 1 using Lemma 3 Branch 1 & Branch 2 (eq:k2T, lines 902-921)
private lemma sum_avgGeomTruncExp_tight_le {T : ℕ} (hT : 1 ≤ T)
    {μ₁ y : ℝ} (hy0 : 0 < y) (hyμ : y < μ₁) (hμ1 : μ₁ ≤ 1) :
    let Δ' := μ₁ - y
    ∑ j ∈ Finset.range T, avgGeomTruncExp j μ₁ y T ≤
      4 * Real.log (T : ℝ) / Δ' ^ 2 + 2 / Δ' ^ 2 + 1 / Δ' ^ 4 + 9 / Δ' ^ 3 + 16 := by
  intro Δ'
  have hΔ' : 0 < Δ' := sub_pos.mpr hyμ
  have hμ0 : 0 < μ₁ := lt_trans hy0 hyμ
  have hy1 : y < 1 := lt_of_lt_of_le hyμ hμ1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hΔle1y : Δ' ≤ 1 - y := by dsimp [Δ']; linarith
  have hΔle1 : Δ' ≤ 1 := by dsimp [Δ']; linarith
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  by_cases hμlt : μ₁ < 1
  · set R := μ₁ * (1 - y) / (y * (1 - μ₁))
    set D := bernoulliKL y μ₁
    have h1μ : 0 < 1 - μ₁ := sub_pos.mpr hμlt
    have hRgt1 : 1 < R := by dsimp [R]; rw [one_lt_div (mul_pos hy0 h1μ)]; nlinarith
    have hRpos : 0 < R := by linarith
    have hDpos : 0 < D := bernoulliKL_pos hy0 hyμ hμlt
    have hDpin : 2 * Δ' ^ 2 ≤ D := bernoulliKL_ge_pinsker hy0 hyμ hμlt
    have hlogR_pos : 0 < Real.log R := Real.log_pos hRgt1
    set K := y / D * Real.log R
    have hKpos : 0 < K := by positivity
    set J := Nat.ceil (4 * Real.log (T : ℝ) / Δ' ^ 2)
    set J0 := Nat.ceil K
    -- Bound y * log R <= (D + 1) / Δ'
    have hylogR : y * Real.log R ≤ (D + 1) / Δ' := by
      have h1 : Real.log R = Real.log (μ₁ / y) + Real.log ((1 - y) / (1 - μ₁)) := by
        dsimp [R]; rw [show μ₁ * (1 - y) / (y * (1 - μ₁)) = (μ₁ / y) * ((1 - y) / (1 - μ₁)) from mul_div_mul_comm _ _ _ _,
          Real.log_mul (ne_of_gt (div_pos hμ0 hy0)) (ne_of_gt (div_pos h1y h1μ))]
      have h2 : y * Real.log (μ₁ / y) ≤ μ₁ := by
        have := Real.log_le_sub_one_of_pos (div_pos hμ0 hy0)
        have hm := mul_le_mul_of_nonneg_left this (le_of_lt hy0)
        have h' : y * (μ₁ / y - 1) = μ₁ - y := by field_simp
        linarith
      have h3 : (1 - y) * Real.log ((1 - y) / (1 - μ₁)) = D + y * Real.log (μ₁ / y) := by
        dsimp [D, bernoulliKL]
        have : Real.log (μ₁ / y) = -Real.log (y / μ₁) := by rw [← Real.log_inv, inv_div]
        rw [this]; ring
      have h4 : y * Real.log ((1 - y) / (1 - μ₁)) ≤ y / (1 - y) * (D + 1) := by
        rw [show y * Real.log ((1 - y) / (1 - μ₁)) = y / (1 - y) * ((1 - y) * Real.log ((1 - y) / (1 - μ₁))) by field_simp, h3]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : y * Real.log (μ₁ / y) ≤ 1 := by linarith
      have h6 : 1 + y / (1 - y) * (D + 1) ≤ (D + 1) / (1 - y) := by
        rw [show (D + 1) / (1 - y) = (D + 1 - y * (D + 1)) / (1 - y) + y / (1 - y) * (D + 1) by ring]
        have : 1 ≤ (D + 1 - y * (D + 1)) / (1 - y) := by
          rw [one_le_div h1y]; nlinarith
        linarith
      calc y * Real.log R = y * Real.log (μ₁ / y) + y * Real.log ((1 - y) / (1 - μ₁)) := by rw [h1]; ring
        _ ≤ 1 + y / (1 - y) * (D + 1) := by linarith
        _ ≤ (D + 1) / (1 - y) := h6
        _ ≤ (D + 1) / Δ' := div_le_div_of_nonneg_left (by linarith) hΔ' hΔle1y
    have hK_le : K ≤ (D + 1) / (Δ' * D) := by
      dsimp [K]
      calc y / D * Real.log R = (y * Real.log R) / D := by ring
        _ ≤ ((D + 1) / Δ') / D := div_le_div_of_nonneg_right hylogR (le_of_lt hDpos)
        _ = (D + 1) / (Δ' * D) := by ring
    -- Split range T into: j < J0 & j < J, J0 <= j < J, and j >= J
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not (Finset.range T) (· < J)
      (fun j => avgGeomTruncExp j μ₁ y T)).symm
    have hsplit2 := (Finset.sum_filter_add_sum_filter_not ((Finset.range T).filter (· < J)) (· < J0)
      (fun j => avgGeomTruncExp j μ₁ y T)).symm
    simp only [Finset.filter_filter] at hsplit2
    rw [hsplit1, hsplit2]
    have hpart_large : (∑ j ∈ (Finset.range T).filter (fun j => ¬ j < J), avgGeomTruncExp j μ₁ y T) ≤ 16 := by
      calc _ ≤ ∑ _j ∈ (Finset.range T).filter (fun j => ¬ j < J), (16 / (T : ℝ)) :=
            Finset.sum_le_sum fun j hj => (aux_proof_5 T hT μ₁ y hy0 hyμ hμlt j).2.2
              ((Nat.le_ceil _).trans (Nat.cast_le.mpr (not_lt.mp (Finset.mem_filter.mp hj).2)))
        _ = (((Finset.range T).filter (fun j => ¬ j < J)).card : ℝ) * (16 / (T : ℝ)) := by simp
        _ ≤ (T : ℝ) * (16 / (T : ℝ)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range T)) (by positivity)
        _ = 16 := by field_simp
    -- Bound the constant 1 term across all j < J, the μ₁/Δ' e^{-Dj} term across all j < J,
    -- the 2/(1-y) term across j < J0, and the R^y/(1-y) e^{-Dj} term across j >= J0!
    have hsum_mid_low :
        (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ j < J0), avgGeomTruncExp j μ₁ y T) +
        (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ ¬ j < J0), avgGeomTruncExp j μ₁ y T) ≤
        (J : ℝ) + (J0 : ℝ) * (2 / (1 - y)) +
        (R ^ y / (1 - y)) * (∑ j ∈ Finset.Ico J0 (max J0 T), Real.exp (-D * (j : ℝ))) +
        (μ₁ / Δ') * (∑ j ∈ Finset.range T, Real.exp (-D * (j : ℝ))) := by
      have hp1 : (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ j < J0), avgGeomTruncExp j μ₁ y T) ≤
          ∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ j < J0),
            (1 + 2 / (1 - y) + μ₁ / Δ' * Real.exp (-D * (j : ℝ))) :=
        Finset.sum_le_sum fun j hj => avgGeomTruncExp_uniform_small hT hy0 hyμ hμlt j
      have hp2 : (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ ¬ j < J0), avgGeomTruncExp j μ₁ y T) ≤
          ∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ ¬ j < J0),
            (1 + R ^ y / (1 - y) * Real.exp (-D * (j : ℝ)) + μ₁ / Δ' * Real.exp (-D * (j : ℝ))) :=
        Finset.sum_le_sum fun j hj => by
          have ⟨h1, h2⟩ := (Finset.mem_filter.mp hj).2
          have hgeK : K ≤ (j : ℝ) := (Nat.le_ceil K).trans (Nat.cast_le.mpr (not_lt.mp h2))
          have hltJ : (j : ℝ) < 4 * Real.log (T : ℝ) / Δ' ^ 2 := by
            by_contra hc; push_neg at hc
            have := Nat.ceil_le.mpr hc; omega
          exact (aux_proof_5 T hT μ₁ y hy0 hyμ hμlt j).2.1 hgeK hltJ
      have hconst1 : (∑ _j ∈ (Finset.range T).filter (fun j => j < J ∧ j < J0), (1 : ℝ)) +
          (∑ _j ∈ (Finset.range T).filter (fun j => j < J ∧ ¬ j < J0), (1 : ℝ)) ≤ (J : ℝ) := by
        have h := Finset.sum_filter_add_sum_filter_not ((Finset.range T).filter (· < J)) (· < J0)
          (fun _ : ℕ => (1 : ℝ))
        simp only [Finset.filter_filter] at h
        rw [h, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_card fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2).trans_eq
          (Finset.card_range J)
      have hconst2 : (∑ _j ∈ (Finset.range T).filter (fun j => j < J ∧ j < J0), (2 / (1 - y))) ≤
          (J0 : ℝ) * (2 / (1 - y)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcardJ0 : ((Finset.range T).filter (fun j => j < J ∧ j < J0)).card ≤ J0 :=
          (Finset.card_le_card fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.2).trans_eq
            (Finset.card_range J0)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardJ0) (by positivity)
      have hexp1 : (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ ¬ j < J0),
          R ^ y / (1 - y) * Real.exp (-D * (j : ℝ))) ≤
          (R ^ y / (1 - y)) * (∑ j ∈ Finset.Ico J0 (max J0 T), Real.exp (-D * (j : ℝ))) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
        intro j hj; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hj ⊢
        exact ⟨by omega, by omega⟩
      have hexp2 : (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ j < J0), μ₁ / Δ' * Real.exp (-D * (j : ℝ))) +
          (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ ¬ j < J0), μ₁ / Δ' * Real.exp (-D * (j : ℝ))) ≤
          (μ₁ / Δ') * (∑ j ∈ Finset.range T, Real.exp (-D * (j : ℝ))) := by
        have h := Finset.sum_filter_add_sum_filter_not ((Finset.range T).filter (· < J)) (· < J0)
          (fun j : ℕ => μ₁ / Δ' * Real.exp (-D * (j : ℝ)))
        simp only [Finset.filter_filter] at h
        rw [h, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
      simp only [Finset.sum_add_distrib] at hp1 hp2
      linarith
    have hshift : (R ^ y / (1 - y)) * (∑ j ∈ Finset.Ico J0 (max J0 T), Real.exp (-D * (j : ℝ))) ≤
        (1 / (1 - y)) * (2 / min D 1) := by
      have hRy : R ^ y * Real.exp (-D * (J0 : ℝ)) ≤ 1 := by
        have h1 : R ^ y = Real.exp (D * K) := by
          have : Real.log (R ^ y) = D * K := by
            rw [Real.log_rpow hRpos]; dsimp [K]; field_simp [ne_of_gt hDpos]
          rw [← Real.exp_log (Real.rpow_pos_of_pos hRpos y), this]
        rw [h1, ← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Nat.le_ceil K])
      have hreidx : ∑ j ∈ Finset.Ico J0 (max J0 T), Real.exp (-D * (j : ℝ)) =
          Real.exp (-D * (J0 : ℝ)) * ∑ k ∈ Finset.range (max J0 T - J0), Real.exp (-D * (k : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - J0)
          (fun j hj => by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
          (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
          (fun k hk => ⟨J0 + k, Finset.mem_Ico.mpr ⟨by omega, by simp only [Finset.mem_range] at hk; omega⟩, by omega⟩)
          (fun j hj => by
            rw [← Real.exp_add]; congr 1
            have : ((j - J0 : ℕ) : ℝ) = (j : ℝ) - (J0 : ℝ) := Nat.cast_sub (Finset.mem_Ico.mp hj).1
            rw [this]; ring)
      rw [hreidx]
      calc (R ^ y / (1 - y)) * (Real.exp (-D * (J0 : ℝ)) *
              ∑ k ∈ Finset.range (max J0 T - J0), Real.exp (-D * (k : ℝ)))
          = (R ^ y * Real.exp (-D * (J0 : ℝ))) *
              ((1 / (1 - y)) * ∑ k ∈ Finset.range (max J0 T - J0), Real.exp (-D * (k : ℝ))) := by ring
        _ ≤ 1 * ((1 / (1 - y)) * (2 / min D 1)) :=
            mul_le_mul hRy (mul_le_mul_of_nonneg_left (sum_exp_neg_le hDpos _) (by positivity))
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _))) zero_le_one
        _ = (1 / (1 - y)) * (2 / min D 1) := one_mul _
    have hD_inv : 2 / min D 1 ≤ 3 / Δ' ^ 2 := by
      by_cases hD1 : D ≤ 1
      · rw [min_eq_left hD1]
        have h1 : 2 / D ≤ 1 / Δ' ^ 2 := by
          rw [div_le_div_iff₀ hDpos (by positivity)]; linarith
        have hsum : 1 / Δ' ^ 2 + 2 / Δ' ^ 2 = 3 / Δ' ^ 2 := by ring
        linarith [show 0 < 2 / Δ' ^ 2 by positivity]
      · rw [min_eq_right (le_of_not_ge hD1), div_one]
        have : 2 ≤ 2 / Δ' ^ 2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
        have hsum : 2 / Δ' ^ 2 + 1 / Δ' ^ 2 = 3 / Δ' ^ 2 := by ring
        linarith [show 0 < 1 / Δ' ^ 2 by positivity]
    have hJ_le : (J : ℝ) ≤ 4 * Real.log (T : ℝ) / Δ' ^ 2 + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by have := Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT); positivity))
    have hJ0_le : (J0 : ℝ) ≤ K + 1 := le_of_lt (Nat.ceil_lt_add_one (le_of_lt hKpos))
    have hJ0_mul : (J0 : ℝ) * (2 / (1 - y)) ≤ K * (2 / (1 - y)) + 2 / (1 - y) := by
      have := mul_le_mul_of_nonneg_right hJ0_le (show 0 ≤ 2 / (1 - y) by positivity); linarith
    have hterm_K : K * (2 / (1 - y)) ≤ 2 / Δ' ^ 2 + 1 / Δ' ^ 4 := by
      calc K * (2 / (1 - y))
          ≤ ((D + 1) / (Δ' * D)) * (2 / Δ') := mul_le_mul hK_le (div_le_div_of_nonneg_left (by norm_num) hΔ' hΔle1y)
              (by positivity) (by positivity)
        _ = 2 / Δ' ^ 2 + 2 / (Δ' ^ 2 * D) := by field_simp [ne_of_gt hΔ', ne_of_gt hDpos]
        _ ≤ 2 / Δ' ^ 2 + 1 / Δ' ^ 4 := by
            have : 2 / (Δ' ^ 2 * D) ≤ 1 / Δ' ^ 4 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
            linarith
    have hterm_sum : (1 / (1 - y)) * (2 / min D 1) + (μ₁ / Δ') * (∑ j ∈ Finset.range T, Real.exp (-D * (j : ℝ))) ≤
        6 / Δ' ^ 3 := by
      have h1 : (1 / (1 - y)) * (2 / min D 1) ≤ (1 / Δ') * (3 / Δ' ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_left zero_le_one hΔ' hΔle1y) hD_inv (by positivity) (by positivity)
      have h2 : (μ₁ / Δ') * (∑ j ∈ Finset.range T, Real.exp (-D * (j : ℝ))) ≤ (1 / Δ') * (3 / Δ' ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right (le_of_lt hμlt) (le_of_lt hΔ'))
          ((sum_exp_neg_le hDpos T).trans hD_inv)
          (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
      calc _ ≤ (1 / Δ') * (3 / Δ' ^ 2) + (1 / Δ') * (3 / Δ' ^ 2) := add_le_add h1 h2
        _ = 6 / Δ' ^ 3 := by ring
    have hslack : 1 + 2 / (1 - y) ≤ 3 / Δ' ^ 3 := by
      have h1 : 2 / (1 - y) ≤ 2 / Δ' := div_le_div_of_nonneg_left (by norm_num) hΔ' hΔle1y
      have h2 : 1 ≤ 1 / Δ' ^ 3 := (one_le_div (by positivity)).mpr (by nlinarith)
      have h3 : 2 / Δ' ≤ 2 / Δ' ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      calc 1 + 2 / (1 - y) ≤ 1 / Δ' ^ 3 + 2 / Δ' ^ 3 := add_le_add h2 (h1.trans h3)
        _ = 3 / Δ' ^ 3 := by ring
    have hsum_mid_low' : (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ j < J0), avgGeomTruncExp j μ₁ y T) +
        (∑ j ∈ (Finset.range T).filter (fun j => j < J ∧ ¬ j < J0), avgGeomTruncExp j μ₁ y T) ≤
        (J : ℝ) + (J0 : ℝ) * (2 / (1 - y)) + 6 / Δ' ^ 3 := by
      linarith [hsum_mid_low, hshift, hterm_sum]
    have hK_tot : (J0 : ℝ) * (2 / (1 - y)) ≤ 2 / Δ' ^ 2 + 1 / Δ' ^ 4 + 2 / (1 - y) := by
      linarith [hJ0_mul, hterm_K]
    have hsum9 : 6 / Δ' ^ 3 + 3 / Δ' ^ 3 = 9 / Δ' ^ 3 := by ring
    linarith [hsum_mid_low', hpart_large, hJ_le, hK_tot, hslack, hsum9]
  · have hμeq : μ₁ = 1 := le_antisymm hμ1 (not_lt.mp hμlt)
    subst hμeq
    have hterm : ∀ j : ℕ, avgGeomTruncExp j 1 y T ≤ (1 / Δ') * Real.exp (-Δ' * (j : ℝ)) := by
      intro j; unfold avgGeomTruncExp
      have heq : ∑ s ∈ Finset.range (j + 1), binomPMF j 1 s * geomTrialsTruncExp j s y T =
          geomTrialsTruncExp j j y T := by
        rw [Finset.sum_eq_single j]
        · rw [binomPMF_one_prob j j le_rfl]; simp
        · intro s hs hne
          rw [binomPMF_one_prob j s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)), if_neg hne, zero_mul]
        · intro h; simp at h
      rw [heq]
      have h1 := geomTrialsTruncExp_le_inv_sub_one (j := j) (s := j) le_rfl (le_of_lt hy0) hy1 T
      have hcdf : binomCDF (j + 1) y (j : ℝ) = 1 - y ^ (j + 1) := by
        have ht := one_sub_binomCDF_nat_eq_tailGe (j + 1) y j
        have htail : binomTailGe (j + 1) y (j + 1) = y ^ (j + 1) := by
          unfold binomTailGe
          have hf : (Finset.range (j + 2)).filter (fun k => j + 1 ≤ k) = {j + 1} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
          rw [hf, Finset.sum_singleton]; unfold binomPMF; simp
        linarith
      rw [hcdf] at h1
      have hpow_le : y ^ (j + 1) ≤ Real.exp (-Δ' * (j : ℝ)) := by
        have h1' : y ≤ Real.exp (-Δ') := by linarith [Real.add_one_le_exp (-Δ')]
        calc y ^ (j + 1) ≤ y ^ j := by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (le_of_lt hy0) j) (le_of_lt hy1)
          _ ≤ (Real.exp (-Δ')) ^ j := pow_le_pow_left₀ (le_of_lt hy0) h1' j
          _ = Real.exp (-Δ' * (j : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hden : Δ' ≤ 1 - y ^ (j + 1) := by
        have := pow_le_pow_of_le_one (le_of_lt hy0) (le_of_lt hy1) (show 1 ≤ j + 1 by omega)
        simp only [pow_one] at this; dsimp [Δ']; linarith
      calc geomTrialsTruncExp j j y T ≤ 1 / (1 - y ^ (j + 1)) - 1 := h1
        _ = y ^ (j + 1) / (1 - y ^ (j + 1)) := by
            have hne : 1 - y ^ (j + 1) ≠ 0 := by linarith
            field_simp [hne]; ring
        _ ≤ Real.exp (-Δ' * (j : ℝ)) / Δ' := div_le_div₀ (le_of_lt (Real.exp_pos _)) hpow_le hΔ' hden
        _ = (1 / Δ') * Real.exp (-Δ' * (j : ℝ)) := by ring
    have hsum : ∑ j ∈ Finset.range T, avgGeomTruncExp j 1 y T ≤ 2 / Δ' ^ 2 := by
      calc _ ≤ (1 / Δ') * ∑ j ∈ Finset.range T, Real.exp (-Δ' * (j : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hterm j
        _ ≤ (1 / Δ') * (2 / min Δ' 1) := mul_le_mul_of_nonneg_left (sum_exp_neg_le hΔ' T) (by positivity)
        _ = 2 / Δ' ^ 2 := by rw [min_eq_left hΔle1]; ring
    have hlog0 : 0 ≤ 4 * Real.log (T : ℝ) / Δ' ^ 2 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT); positivity
    linarith [show 0 ≤ 1 / Δ' ^ 4 by positivity, show 0 ≤ 9 / Δ' ^ 3 by positivity]

/-- Proof of Theorem 1 (two-armed stochastic bandit regret bound `O(ln T / Δ + 1 / Δ^3)`). -/
theorem prove_claim_1 : claim_1 := by
  intro ν hprob hsupp hgap
  refine ⟨120, by norm_num, 3, fun T hT => ?_⟩
  rw [genRegretExp_eq_tsRegretExp (by omega) ν hprob hsupp T]
  let μ : Fin 2 → unitInterval := fun i => clampUnit (armMean (ν i))
  have hm0 : (μ 0 : ℝ) = armMean (ν 0) := clampUnit_coe_eq_of_mem (armMean_mem_Icc (hsupp 0))
  have hm1 : (μ 1 : ℝ) = armMean (ν 1) := clampUnit_coe_eq_of_mem (armMean_mem_Icc (hsupp 1))
  set Δ := armMean (ν 0) - armMean (ν 1)
  have hΔpos : 0 < Δ := sub_pos.mpr hgap
  have hΔle1 : Δ ≤ 1 := by
    have h0 := armMean_mem_Icc (hsupp 0); have h1 := armMean_mem_Icc (hsupp 1); dsimp [Δ]; linarith [h0.2, h1.1]
  have hreg := tsRegretExp_eq_sum_plays (by omega) μ (T := T)
  have herase : (Finset.univ.erase (⟨0, by omega⟩ : Fin 2)) = {1} := by
    ext x; fin_cases x <;> simp
  rw [herase, Finset.sum_singleton] at hreg
  have hm0' : (μ ⟨0, by omega⟩ : ℝ) = armMean (ν 0) := hm0
  rw [hm0', hm1] at hreg
  rw [hreg]
  have hp := two_arm_plays_le (by omega : 1 ≤ T) μ (by rwa [hm0, hm1])
  rw [hm0, hm1] at hp
  have hE2 := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin T))) fun (t : Fin T) _ =>
    (show (tsMeasure 2 T T μ).real (tsEventE2 μ t)ᶜ ≤ 2 / (T : ℝ) ^ 2 by
      have hc := probReal_compl_eq_one_sub (μ := tsMeasure 2 T T μ) (s := tsEventE2 μ t) (by
        unfold tsEventE2
        exact (measurableSet_le (measurable_tsThetaAt (N := 2) (by decide) le_rfl 1 t) measurable_const).union
          (measurableSet_lt ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (N := 2) (by decide) le_rfl 1 t.val))
            measurable_const))
      linarith [aux_proof_4 T (by omega : 1 ≤ T) μ (by rwa [hm0, hm1]) t])
  have hE2_tot : (T : ℝ) * ∑ t : Fin T, (tsMeasure 2 T T μ).real (tsEventE2 μ t)ᶜ ≤ 2 := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
    calc _ ≤ (T : ℝ) * ∑ _t : Fin T, (2 / (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hE2 (le_of_lt hTpos)
      _ = (T : ℝ) * ((T : ℝ) * (2 / (T : ℝ) ^ 2)) := by simp
      _ = 2 := by field_simp
  set y := armMean (ν 1) + Δ / 2
  have hy0 : 0 < y := by dsimp [y]; linarith [(armMean_mem_Icc (hsupp 1)).1]
  have hyμ : y < armMean (ν 0) := by dsimp [y, Δ]; linarith
  have hμ1 : armMean (ν 0) ≤ 1 := (armMean_mem_Icc (hsupp 0)).2
  have hX := sum_avgGeomTruncExp_tight_le (by omega : 1 ≤ T) hy0 hyμ hμ1
  have hΔ' : armMean (ν 0) - y = Δ / 2 := by dsimp [y, Δ]; ring
  rw [hΔ'] at hX
  have hL_le : (Nat.ceil (tsThreshold T Δ) : ℝ) ≤ 24 * Real.log (T : ℝ) / Δ ^ 2 + 1 := by
    have hnn : 0 ≤ tsThreshold T Δ := by unfold tsThreshold; positivity
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hplays : (∫ ω, (tsPlaysAt (by omega) le_rfl ω 1 T : ℝ) ∂(tsMeasure 2 T T μ)) ≤
      40 * Real.log (T : ℝ) / Δ ^ 2 + 8 / Δ ^ 2 + 16 / Δ ^ 4 + 72 / Δ ^ 3 + 19 := by
    have hsimp : 4 * Real.log (T : ℝ) / (Δ / 2) ^ 2 + 2 / (Δ / 2) ^ 2 + 1 / (Δ / 2) ^ 4 +
        9 / (Δ / 2) ^ 3 + 16 =
        16 * Real.log (T : ℝ) / Δ ^ 2 + 8 / Δ ^ 2 + 16 / Δ ^ 4 + 72 / Δ ^ 3 + 16 := by ring
    have hL' : 24 * Real.log (T : ℝ) / Δ ^ 2 + 16 * Real.log (T : ℝ) / Δ ^ 2 =
        40 * Real.log (T : ℝ) / Δ ^ 2 := by ring
    linarith
  have hfin : Δ * (40 * Real.log (T : ℝ) / Δ ^ 2 + 8 / Δ ^ 2 + 16 / Δ ^ 4 + 72 / Δ ^ 3 + 19) ≤
      120 * (Real.log (T : ℝ) / Δ + 1 / Δ ^ 3) := by
    have heq : Δ * (40 * Real.log (T : ℝ) / Δ ^ 2 + 8 / Δ ^ 2 + 16 / Δ ^ 4 + 72 / Δ ^ 3 + 19) =
        40 * (Real.log (T : ℝ) / Δ) + 8 / Δ + 16 / Δ ^ 3 + 72 / Δ ^ 2 + 19 * Δ := by field_simp
    rw [heq]
    have h1 : 1 / Δ ≤ 1 / Δ ^ 3 := by rw [div_le_div_iff₀ hΔpos (by positivity)]; nlinarith
    have h2 : 1 / Δ ^ 2 ≤ 1 / Δ ^ 3 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hsq : Δ ^ 2 ≤ 1 := by nlinarith
    have h3 : Δ ≤ 1 / Δ ^ 3 := by rw [le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul hsq hsq (sq_nonneg Δ) zero_le_one]
    have hlog0 : 0 ≤ Real.log (T : ℝ) / Δ := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ (T : ℝ) by exact_mod_cast (show 1 ≤ T by omega)); positivity
    have hinv_sum : 8 / Δ + 16 / Δ ^ 3 + 72 / Δ ^ 2 + 19 * Δ ≤ 120 / Δ ^ 3 := by
      have h8 : 8 / Δ ≤ 8 / Δ ^ 3 := by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)
      have h72 : 72 / Δ ^ 2 ≤ 72 / Δ ^ 3 := by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 72)
      have h19 : 19 * Δ ≤ 19 / Δ ^ 3 := by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 19)
      linarith [show 0 < 1 / Δ ^ 3 by positivity,
        show (8 : ℝ) / Δ ^ 3 + 16 / Δ ^ 3 + 72 / Δ ^ 3 + 19 / Δ ^ 3 = 115 / Δ ^ 3 by ring,
        show (115 : ℝ) / Δ ^ 3 ≤ 120 / Δ ^ 3 by exact div_le_div_of_nonneg_right (by norm_num) (by positivity)]
    linarith [show (40 : ℝ) * (Real.log (T : ℝ) / Δ) ≤ 120 * (Real.log (T : ℝ) / Δ) by linarith,
      show 120 * (Real.log (T : ℝ) / Δ + 1 / Δ ^ 3) = 120 * (Real.log (T : ℝ) / Δ) + 120 / Δ ^ 3 by ring]
  exact (mul_le_mul_of_nonneg_left hplays (le_of_lt hΔpos)).trans hfin

-- Deterministic regret decomposition for N-armed TS (eq:R-V, lines 470-515)
private lemma n_arm_regret_decomp {N T : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T)
    (μ : Fin N → unitInterval)
    (hgap : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (ω : tsSpace N T T) :
    letI := Classical.propDecidable
    tsRegret (by omega) μ ω ≤
      (∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) *
          ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) +
         ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)))) +
      (∑ j ∈ Finset.range T,
        ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
          ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            (tsV (by omega) μ ω j ℓ a : ℝ) * (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)))) +
      2 * ∑ t : Fin T, if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0 := by
  classical
  have h1 : tsRegret (by omega) μ ω =
      (∑ t ∈ Finset.univ.filter (fun t : Fin T =>
          tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
          ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)),
        ((μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ))) +
      (∑ t ∈ Finset.univ.filter (fun t : Fin T =>
          tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)),
        ((μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ))) := by
    unfold tsRegret
    have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Fin T => tsArmAt (by omega) le_rfl ω t = ⟨0, by omega⟩)
      (fun t : Fin T => (μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ))).symm
    have hz : ∑ t ∈ Finset.univ.filter (fun t : Fin T => tsArmAt (by omega) le_rfl ω t = ⟨0, by omega⟩),
        ((μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [(Finset.mem_filter.mp ht).2, sub_self]
    rw [hsplit, hz, zero_add]
    have hsp2 := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (fun t : Fin T => ¬ tsArmAt (by omega) le_rfl ω t = ⟨0, by omega⟩))
      (fun t : Fin T => tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))
      (fun t : Fin T => (μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ))).symm
    simp only [Finset.filter_filter] at hsp2
    rw [hsp2, add_comm]
    have he1 : (Finset.univ.filter fun t : Fin T =>
        tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
        ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)) =
      Finset.univ.filter fun t : Fin T =>
        ¬ tsArmAt (by omega) le_rfl ω t = ⟨0, by omega⟩ ∧
        ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    have he2 : (Finset.univ.filter fun t : Fin T =>
        tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)) =
      Finset.univ.filter fun t : Fin T =>
        ¬ tsArmAt (by omega) le_rfl ω t = ⟨0, by omega⟩ ∧
        tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
      exact ⟨fun h => ⟨h.1, h⟩, fun h => h.2⟩
    rw [he1, he2]
  rw [h1]
  have hunsat : (∑ t ∈ Finset.univ.filter (fun t : Fin T =>
        tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
        ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)),
      ((μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ))) ≤
      ∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) *
          ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) +
         ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := tsArmAt (by omega) le_rfl ω)
      (t := Finset.univ.erase (⟨0, by omega⟩ : Fin N))
      (fun t ht => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ht).2.1, Finset.mem_univ _⟩)]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu0 : u ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hu).1
    have hΔu : 0 < (μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ) := sub_pos.mpr (hgap u hu0)
    have hconst : ∑ t ∈ (Finset.univ.filter (fun t : Fin T =>
          tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
          ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))).filter
          (fun t => tsArmAt (by omega) le_rfl ω t = u),
        ((μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ)) =
        (((Finset.univ.filter (fun t : Fin T =>
          tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
          ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))).filter
          (fun t => tsArmAt (by omega) le_rfl ω t = u)).card : ℝ) *
        ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) :=
      (Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]).trans
        (by rw [Finset.sum_const, nsmul_eq_mul])
    rw [hconst]
    set S_u := (Finset.univ.filter (fun t : Fin T =>
      tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
      ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))).filter
      (fun t => tsArmAt (by omega) le_rfl ω t = u)
    set Lu := Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)))
    have hcard_le : S_u.card ≤ Lu := by
      have hinj : Set.InjOn (fun t : Fin T => tsPlaysAt (by omega) le_rfl ω u t.val) (S_u : Set (Fin T)) := by
        intro t₁ ht₁ t₂ ht₂ heq; by_contra hne
        have haux : ∀ x y : Fin T, x ∈ S_u → y ∈ S_u → x.val < y.val →
            tsPlaysAt (by omega) le_rfl ω u x.val < tsPlaysAt (by omega) le_rfl ω u y.val := by
          intro x y hx _ hxy
          have hs := tsPlaysAt_step (by omega) le_rfl ω u x
          rw [if_pos (Finset.mem_filter.mp hx).2] at hs
          have hm := tsPlaysAt_mono (by omega) le_rfl ω u (show x.val + 1 ≤ y.val by omega)
          omega
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · exact (ne_of_lt (haux t₁ t₂ ht₁ ht₂ h)) heq
        · exact (ne_of_gt (haux t₂ t₁ ht₂ ht₁ h)) heq
      have hmaps : S_u.image (fun t : Fin T => tsPlaysAt (by omega) le_rfl ω u t.val) ⊆ Finset.range Lu := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
        have hns := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2
        rw [(Finset.mem_filter.mp ht).2] at hns
        have hlt : (tsPlaysAt (by omega) le_rfl ω u t.val : ℝ) < tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) := by
          unfold tsInSaturated at hns; push_neg at hns; exact hns hu0
        refine Finset.mem_range.mpr ?_; by_contra hc; push_neg at hc
        linarith [(Nat.le_ceil _).trans (Nat.cast_le.mpr hc)]
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hmaps).trans_eq (Finset.card_range Lu)
    have hLule : (Lu : ℝ) ≤ tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by unfold tsThreshold; positivity))
    nlinarith [show (S_u.card : ℝ) ≤ (Lu : ℝ) by exact_mod_cast hcard_le]
  have hsat : (∑ t ∈ Finset.univ.filter (fun t : Fin T =>
        tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)),
      ((μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ))) ≤
      (∑ j ∈ Finset.range T,
        ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
          ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            (tsV (by omega) μ ω j ℓ a : ℝ) * (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)))) +
      2 * ∑ t : Fin T, if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0 := by
    have hpw_sat : ∀ t : Fin T,
        tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t) →
        ((μ ⟨0, by omega⟩ : ℝ) - (μ (tsArmAt (by omega) le_rfl ω t) : ℝ)) ≤
          (∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
            ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
              if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
                 tsMCountBefore (by omega) μ ω j t = ℓ ∧ tsIsBestSaturated (by omega) μ ω t a
              then 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) else 0) +
          (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) := by
      intro t hsat_t
      set i := tsArmAt (by omega) le_rfl ω t
      have hi0 : i ≠ ⟨0, by omega⟩ := hsat_t.1
      have hΔi_le1 : (μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ) ≤ 1 := by
        linarith [(μ ⟨0, by omega⟩).2.2, (μ i).2.1]
      by_cases hE : ω ∈ tsEventE (by omega) le_rfl μ t
      · simp only [Set.mem_compl_iff, hE, not_true_eq_false, if_false, add_zero]
        have hnotM : ¬ tsEventM (by omega) μ ω t := by
          intro hM
          have h1 := hM i hsat_t
          have h2 := (hE i hsat_t).2
          have hmax := argmaxFin_le (by omega) (fun r =>
            ω.2 t r ⟨min (tsSuccAt (by omega) le_rfl ω r t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                     ⟨min (tsFailAt (by omega) le_rfl ω r t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) ⟨0, by omega⟩
          change tsThetaAt (by omega) le_rfl ω ⟨0, by omega⟩ t ≤ tsThetaAt (by omega) le_rfl ω i t at hmax
          linarith
        set j := tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t.val
        have hjT : j < T := (tsPlaysAt_le (by omega) le_rfl ω ⟨0, by omega⟩ t.val (le_of_lt t.isLt)).trans_lt t.isLt
        have hinI : tsInInterval (by omega) ω j t := ⟨rfl, hi0⟩
        set ℓ := tsMCountBefore (by omega) μ ω j t
        have hℓ_le : ℓ ≤ tsGamma (by omega) μ ω j :=
          Finset.card_le_card fun r hr => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
        let satSet := (Finset.univ : Finset (Fin N)).filter (fun r => tsInSaturated (by omega) le_rfl μ ω t.val r)
        have hsat_ne : satSet.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsat_t⟩⟩
        -- Choose best saturated arm a (max μ_a, breaking ties by min val)
        have hex_best : ∃ a : Fin N, tsIsBestSaturated (by omega) μ ω t a := by
          let score : Fin N → ℝ := fun r => (μ r : ℝ) - (r.val : ℝ) / ((N : ℝ) + 1) *
            0
          -- Simply induct on satSet to pick argmax of (μ r, -r.val)!
          have hbest_aux : ∀ S : Finset (Fin N), S.Nonempty →
              ∃ a ∈ S, ∀ r ∈ S, (μ r : ℝ) < (μ a : ℝ) ∨ ((μ r : ℝ) = (μ a : ℝ) ∧ a.val ≤ r.val) := by
            intro S; refine Finset.Nonempty.cons_induction ?_ ?_
            · intro x; exact ⟨x, Finset.mem_singleton_self x, fun r hr => by
                rw [Finset.mem_singleton.mp hr]; right; exact ⟨rfl, le_rfl⟩⟩
            · intro x T hx hT ⟨b, hbT, hbmax⟩
              by_cases hcmp : (μ b : ℝ) < (μ x : ℝ) ∨ ((μ b : ℝ) = (μ x : ℝ) ∧ x.val ≤ b.val)
              · refine ⟨x, Finset.mem_cons_self _ _, fun r hr => ?_⟩
                rcases Finset.mem_cons.mp hr with rfl | hrT
                · right; exact ⟨rfl, le_rfl⟩
                · have hrb := hbmax r hrT
                  rcases hcmp with hc | ⟨he, hle⟩ <;> rcases hrb with hb | ⟨hbe, hble⟩
                  · left; linarith
                  · left; linarith
                  · left; linarith
                  · right; exact ⟨by linarith, le_trans hle hble⟩
              · refine ⟨b, Finset.mem_cons_of_mem hbT, fun r hr => ?_⟩
                rcases Finset.mem_cons.mp hr with rfl | hrT
                · push_neg at hcmp
                  by_cases he : (μ r : ℝ) = (μ b : ℝ)
                  · right; exact ⟨he, by have := hcmp.2 he.symm; omega⟩
                  · left; exact lt_of_le_of_ne hcmp.1 he
                · exact hbmax r hrT
          rcases hbest_aux satSet hsat_ne with ⟨a, haS, hamax⟩
          exact ⟨a, (Finset.mem_filter.mp haS).2, fun r hr => hamax r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)⟩
        rcases hex_best with ⟨a, ha_best⟩
        have h3Δ : (μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ) ≤ 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) := by
          have h1 := (hE i hsat_t).2
          have h2 := (hE a ha_best.1).1
          have hmax := argmaxFin_le (by omega) (fun r =>
            ω.2 t r ⟨min (tsSuccAt (by omega) le_rfl ω r t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                     ⟨min (tsFailAt (by omega) le_rfl ω r t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) a
          change tsThetaAt (by omega) le_rfl ω a t ≤ tsThetaAt (by omega) le_rfl ω i t at hmax
          linarith
        have hnn : ∀ j' ℓ' a', 0 ≤ (if tsInInterval (by omega) ω j' t ∧ ¬ tsEventM (by omega) μ ω t ∧
            tsMCountBefore (by omega) μ ω j' t = ℓ' ∧ tsIsBestSaturated (by omega) μ ω t a'
            then 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a' : ℝ)) else 0) := fun j' ℓ' a' => by
          split_ifs with h
          · linarith [hgap a' h.2.2.2.1.1]
          · exact le_rfl
        have hle_a : 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ≤
            ∑ a' ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
              if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
                 tsMCountBefore (by omega) μ ω j t = ℓ ∧ tsIsBestSaturated (by omega) μ ω t a'
              then 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a' : ℝ)) else 0 :=
          (show 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) = _ by simp [hinI, hnotM, ha_best, ℓ]).trans_le
            (Finset.single_le_sum (fun a' _ => hnn j ℓ a')
              (Finset.mem_erase.mpr ⟨ha_best.1.1, Finset.mem_univ a⟩))
        have hle_ℓ : _ ≤ ∑ ℓ' ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
            ∑ a' ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), _ :=
          Finset.single_le_sum (fun ℓ' _ => Finset.sum_nonneg fun a' _ => hnn j ℓ' a')
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hℓ_le))
        have hle_j : _ ≤ ∑ j' ∈ Finset.range T, ∑ ℓ' ∈ Finset.range (tsGamma (by omega) μ ω j' + 1),
            ∑ a' ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), _ :=
          Finset.single_le_sum (fun j' _ => Finset.sum_nonneg fun ℓ' _ => Finset.sum_nonneg fun a' _ => hnn j' ℓ' a')
            (Finset.mem_range.mpr hjT)
        exact h3Δ.trans (hle_a.trans (hle_ℓ.trans hle_j))
      · simp only [Set.mem_compl_iff, hE, not_false_eq_true, if_true]
        have hnn : 0 ≤ ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
            ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
              if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
                 tsMCountBefore (by omega) μ ω j t = ℓ ∧ tsIsBestSaturated (by omega) μ ω t a
              then 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) else 0 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a ha => by
            split_ifs
            · linarith [hgap a (Finset.mem_erase.mp ha).1]
            · exact le_rfl
        linarith
    calc _ ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin T => tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)),
            ((∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
              ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
                if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
                   tsMCountBefore (by omega) μ ω j t = ℓ ∧ tsIsBestSaturated (by omega) μ ω t a
                then 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) else 0) +
             (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun t ht => hpw_sat t (Finset.mem_filter.mp ht).2
      _ ≤ ∑ t : Fin T,
            ((∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
              ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
                if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
                   tsMCountBefore (by omega) μ ω j t = ℓ ∧ tsIsBestSaturated (by omega) μ ω t a
                then 3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) else 0) +
             (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun t _ _ =>
            add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun a ha => by
              split_ifs; linarith [hgap a (Finset.mem_erase.mp ha).1]; exact le_rfl)
              (by split_ifs <;> norm_num)
      _ = (∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
            ∑ a ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
              (tsV (by omega) μ ω j ℓ a : ℝ) * (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)))) +
          ∑ t : Fin T, if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0 := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
          congr 1; congr 1; unfold tsV; congr 1; ext t; simp
      _ ≤ _ := by
          linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin T)))
            (f := fun t => if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0)
            fun _ _ => by split_ifs <;> norm_num]
  rw [add_assoc]
  refine (add_le_add hunsat hsat).trans_eq ?_
  refine congrArg₂ (· + ·) (Finset.sum_congr (by ext u; simp) fun _ _ => rfl)
    (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr (by ext a; simp) fun _ _ => rfl)
      (congrArg (2 * ·) (Finset.sum_congr rfl fun t _ => by
        by_cases ht : ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ <;> simp [ht])))

-- === MODULE: M10_Part.lean ===
-- Clean, 100% rigorous version: bound ∑_j E[γ_j | z_0 = w] * X_j(s_w(j)) directly by conditioning on z_0 = w!!
private lemma n_arm_gamma_cond_z0_bound {N T : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T)
    (μ : Fin N → unitInterval)
    (hgap : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (w : Fin T → Bool) :
    let P := tsMeasure N T T μ
    let Zw : Set (tsSpace N T T) := {ω | ω.1 ⟨0, by omega⟩ = w}
    ∀ (hpos : 0 < P.real Zw),
    (∫ ω in Zw, ∑ j ∈ Finset.range T, (tsGamma (by omega) μ ω j : ℝ) ∂P) / P.real Zw ≤
      (∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ)) +
      4 * ((N : ℝ) - 1) := by
  intro P Zw hpos
  classical
  have hpw : ∀ ω : tsSpace N T T,
      ∑ j ∈ Finset.range T, (tsGamma (by omega) μ ω j : ℝ) ≤
      (∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ)) +
      ∑ t : Fin T, if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0 := by
    intro ω
    classical
    have h1 : ∀ j : ℕ, (tsGamma (by omega) μ ω j : ℝ) ≤
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => tsInInterval (by omega) ω j t),
          ((if tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
              ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)
            then (1 : ℝ) else 0) +
           (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0)) := by
      intro j
      unfold tsGamma
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      have hsub : ∑ t ∈ (Finset.univ : Finset (Fin T)).filter (fun t => tsInInterval (by omega) ω j t ∧ tsEventM (by omega) μ ω t), (1 : ℝ) ≤
          ∑ t ∈ (Finset.univ : Finset (Fin T)).filter (fun t => tsInInterval (by omega) ω j t),
            ((if tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
                ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)
              then (1 : ℝ) else 0) +
             (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0)) := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_le_sum fun t _ => ?_
        by_cases hI : tsInInterval (by omega) ω j t
        · simp only [hI, true_and, if_true]
          by_cases hM : tsEventM (by omega) μ ω t
          · rw [if_pos hM]
            by_cases hsat : tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)
            · have hE : ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ := by
                intro hEc
                have hlt := hM _ hsat
                have hle := (hEc _ hsat).2
                have hmax := argmaxFin_le (by omega) (fun r =>
                  ω.2 t r ⟨min (tsSuccAt (by omega) le_rfl ω r t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
                           ⟨min (tsFailAt (by omega) le_rfl ω r t.val) T, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩) ⟨0, by omega⟩
                change tsThetaAt (by omega) le_rfl ω ⟨0, by omega⟩ t ≤
                  tsThetaAt (by omega) le_rfl ω (tsArmAt (by omega) le_rfl ω t) t at hmax
                linarith
              rw [if_pos hE]
              linarith [show (0 : ℝ) ≤ if tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
                ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t) then 1 else 0 by
                  split_ifs <;> norm_num]
            · rw [if_pos ⟨hI.2, hsat⟩]
              linarith [show (0 : ℝ) ≤ if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then 1 else 0 by
                split_ifs <;> norm_num]
          · rw [if_neg hM]; exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        · simp [hI]
      convert hsub
    have hsum_j := Finset.sum_le_sum (s := Finset.range T) fun j _ => h1 j
    have hfib : ∑ j ∈ Finset.range T,
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => tsInInterval (by omega) ω j t),
          ((if tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
              ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)
            then (1 : ℝ) else 0) +
           (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0)) ≤
        ∑ t : Fin T,
          ((if tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
              ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)
            then (1 : ℝ) else 0) +
           (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0)) := by
      calc _ ≤ ∑ j ∈ Finset.range T,
              ∑ t ∈ Finset.univ.filter (fun t : Fin T => tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t.val = j),
                ((if tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
                    ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t)
                  then (1 : ℝ) else 0) +
                 (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩)
              fun _ _ _ => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
        _ = _ := Finset.sum_fiberwise_of_maps_to
              (g := fun t : Fin T => tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t.val)
              (fun t _ => Finset.mem_range.mpr
                ((tsPlaysAt_le (by omega) le_rfl ω ⟨0, by omega⟩ t.val (le_of_lt t.isLt)).trans_lt t.isLt)) _
    have hunsat : ∑ t : Fin T, (if tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
          ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t) then (1 : ℝ) else 0) ≤
        ∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ) := by
      rw [Finset.sum_boole]
      have hcard_eq : (Finset.univ.filter (fun t : Fin T =>
            tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
            ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))).card =
          ∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            ((Finset.univ.filter (fun t : Fin T =>
              tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
              ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))).filter
              (fun t => tsArmAt (by omega) le_rfl ω t = u)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext t; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
            Finset.mem_filter, true_and]
          exact ⟨fun h => ⟨tsArmAt (by omega) le_rfl ω t, h.1, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
        · intro u₁ _ u₂ _ hne; exact Finset.disjoint_left.mpr fun t h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcard_eqR : ((Finset.univ.filter (fun t : Fin T =>
            tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
            ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))).card : ℝ) =
          ∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
            (((Finset.univ.filter (fun t : Fin T =>
              tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
              ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))).filter
              (fun t => tsArmAt (by omega) le_rfl ω t = u)).card : ℝ) := by
        exact_mod_cast hcard_eq
      rw [hcard_eqR]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu0 : u ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hu).1
      set Su := (Finset.univ.filter (fun t : Fin T =>
        tsArmAt (by omega) le_rfl ω t ≠ ⟨0, by omega⟩ ∧
        ¬ tsInSaturated (by omega) le_rfl μ ω t.val (tsArmAt (by omega) le_rfl ω t))).filter
        (fun t => tsArmAt (by omega) le_rfl ω t = u)
      set Lu := Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)))
      have hinj : Set.InjOn (fun t : Fin T => tsPlaysAt (by omega) le_rfl ω u t.val) (Su : Set (Fin T)) := by
        intro t₁ ht₁ t₂ ht₂ heq; by_contra hne
        have haux : ∀ x y : Fin T, x ∈ Su → y ∈ Su → x.val < y.val →
            tsPlaysAt (by omega) le_rfl ω u x.val < tsPlaysAt (by omega) le_rfl ω u y.val := by
          intro x y hx _ hxy
          have hs := tsPlaysAt_step (by omega) le_rfl ω u x
          rw [if_pos (Finset.mem_filter.mp hx).2] at hs
          have hm := tsPlaysAt_mono (by omega) le_rfl ω u (show x.val + 1 ≤ y.val by omega)
          omega
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · exact (ne_of_lt (haux t₁ t₂ ht₁ ht₂ h)) heq
        · exact (ne_of_gt (haux t₂ t₁ ht₂ ht₁ h)) heq
      have hmaps : Su.image (fun t : Fin T => tsPlaysAt (by omega) le_rfl ω u t.val) ⊆ Finset.range Lu := by
        intro k hk; rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
        have hns := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.2
        rw [(Finset.mem_filter.mp ht).2] at hns
        have hlt : (tsPlaysAt (by omega) le_rfl ω u t.val : ℝ) < tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) := by
          unfold tsInSaturated at hns; push_neg at hns; exact hns hu0
        refine Finset.mem_range.mpr ?_; by_contra hc; push_neg at hc
        linarith [(Nat.le_ceil _).trans (Nat.cast_le.mpr hc)]
      have hcle : Su.card ≤ Lu := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_card hmaps).trans_eq (Finset.card_range Lu)
      exact_mod_cast hcle
    rw [Finset.sum_add_distrib] at hfib
    linarith
  -- Now prove P((E(t))^c ∩ Zw) <= (4(N-1)/T^2) * P(Zw) using exact independence of arm 0 tape from arms i != 0!
  have hEz : ∀ t : Fin T, P.real ((tsEventE (by omega) le_rfl μ t)ᶜ ∩ Zw) ≤
      (4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2) * P.real Zw := by
    intro t
    have hPZw : P.real Zw =
        (Measure.pi fun _ : Fin T => bernoulliMeasure true false (μ ⟨0, by omega⟩)).real {w} := by
      have : Zw = ((fun z : tsRewardSpace N T => z ⟨0, by omega⟩) ⁻¹' {w}) ×ˢ Set.univ := by
        ext ω; simp [Zw]
      rw [this, show P = (rewardTapeMeasure N T μ).prod (betaTapeMeasure N T) from rfl,
          Measure.real, Measure.prod_prod, measure_univ, mul_one]
      unfold rewardTapeMeasure
      rw [← Measure.map_apply (measurable_pi_apply (⟨0, by omega⟩ : Fin N)) MeasurableSet.of_discrete,
          (measurePreserving_eval _ (⟨0, by omega⟩ : Fin N)).map_eq]
      rfl
    have hsub : (tsEventE (by omega) le_rfl μ t)ᶜ ∩ Zw ⊆
        ⋃ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
          (({ω | (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 < tsThetaAt (by omega) le_rfl ω i t ∧
              tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) le_rfl ω i t.val : ℝ)} ∩ Zw) ∪
           ({ω | tsThetaAt (by omega) le_rfl ω i t < (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ∧
              tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) le_rfl ω i t.val : ℝ)} ∩ Zw)) := by
      intro ω ⟨hE, hz⟩
      simp only [Set.mem_compl_iff, tsEventE, Set.mem_setOf_eq, not_forall, not_and_or, not_le] at hE
      rcases hE with ⟨i, ⟨hi0, hplay⟩, hbad⟩
      refine Set.mem_biUnion (Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩) ?_
      rcases hbad with hlo | hhi
      · right; exact ⟨⟨hlo, hplay⟩, hz⟩
      · left; exact ⟨⟨hhi, hplay⟩, hz⟩
    -- Each arm i != 0 has P(bad_i^+ ∩ Zw) <= (2/T^2) * P(Zw) and P(bad_i^- ∩ Zw) <= (2/T^2) * P(Zw)
    -- by the exact same proof as per_arm_upper_conc / per_arm_lower_conc with S0set = {w}!
    have hper : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        P.real ({ω | (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 < tsThetaAt (by omega) le_rfl ω i t ∧
            tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) le_rfl ω i t.val : ℝ)} ∩ Zw) +
        P.real ({ω | tsThetaAt (by omega) le_rfl ω i t < (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ∧
            tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) ≤ (tsPlaysAt (by omega) le_rfl ω i t.val : ℝ)} ∩ Zw) ≤
        (4 / (T : ℝ) ^ 2) * P.real Zw := by
      intro i hi
      have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hi).1
      have h1 := per_arm_upper_conc_set hN hT le_rfl μ i hne (hgap i hne) t {w}
      have h2 := per_arm_lower_conc_set hN hT le_rfl μ i hne (hgap i hne) t {w}
      simp only [Set.mem_singleton_iff] at h1 h2
      exact (add_le_add h1 h2).trans_eq (by ring)
    calc P.real ((tsEventE (by omega) le_rfl μ t)ᶜ ∩ Zw)
        ≤ ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N), (4 / (T : ℝ) ^ 2) * P.real Zw :=
          (measureReal_mono hsub (measure_ne_top P _)).trans ((measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun i hi => (measureReal_union_le _ _).trans (hper i hi)))
      _ = (4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2) * P.real Zw := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  rw [div_le_iff₀ hpos]
  have hmeas_E : ∀ t : Fin T, MeasurableSet (tsEventE (by omega) le_rfl μ t)ᶜ := fun t => by
    rw [show tsEventE (by omega) le_rfl μ t = ⋂ i : Fin N, {ω : tsSpace N T T |
      tsInSaturated (by omega) le_rfl μ ω t.val i →
      (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t ∧
      tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2} by
      ext ω; simp [tsEventE]]
    refine (MeasurableSet.iInter fun i => ?_).compl
    have h1 : MeasurableSet {ω : tsSpace N T T | tsInSaturated (by omega) le_rfl μ ω t.val i} := by
      unfold tsInSaturated
      by_cases hi : i = ⟨0, by omega⟩
      · simp [hi]
      · simp only [hi, ne_eq, not_false_eq_true, true_and]
        exact measurableSet_le measurable_const ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (by omega) le_rfl i t.val))
    rw [show {ω : tsSpace N T T |
        tsInSaturated (by omega) le_rfl μ ω t.val i →
        (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t ∧
        tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2} =
      {ω : tsSpace N T T | tsInSaturated (by omega) le_rfl μ ω t.val i}ᶜ ∪
      ({ω | (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t} ∩
       {ω | tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2})
      by ext ω; simp [imp_iff_not_or]]
    exact h1.compl.union ((measurableSet_le measurable_const (measurable_tsThetaAt (by omega) le_rfl i t)).inter
      (measurableSet_le (measurable_tsThetaAt (by omega) le_rfl i t) measurable_const))
  have hint_g : Integrable (fun ω => ∑ j ∈ Finset.range T, (tsGamma (by omega) μ ω j : ℝ)) P :=
    integrable_finsetSum _ fun j _ => Integrable.of_bound
      ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (by
        have heq : (fun ω : tsSpace N T T => tsGamma (by omega) μ ω j) =
            fun ω => ∑ t : Fin T, if tsInInterval (by omega) ω j t ∧ tsEventM (by omega) μ ω t then 1 else 0 := by
          ext ω; unfold tsGamma; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
        rw [heq]; refine Finset.measurable_sum _ fun t _ =>
          Measurable.ite ((measurable_tsInInterval (by omega) j t).inter (measurable_tsEventM (by omega) μ t))
            measurable_const measurable_const)).aestronglyMeasurable
      (T : ℝ) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
  have hint_E : Integrable (fun ω => ∑ t : Fin T, if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) P :=
    integrable_finsetSum _ fun t _ => Integrable.of_bound
      (Measurable.ite (hmeas_E t) measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hZw_meas : MeasurableSet Zw := by
    change MeasurableSet ((fun ω : tsSpace N T T => ω.1 ⟨0, by omega⟩) ⁻¹' {w})
    exact ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).comp measurable_fst) (measurableSet_singleton w)
  have hstep := setIntegral_mono_on hint_g.integrableOn
    ((integrable_const _).add hint_E).integrableOn
    hZw_meas
    (fun ω _ => hpw ω)
  have hadd_rw : ∫ x in Zw, ((fun _ : tsSpace N T T => ∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ)) +
      fun ω => ∑ t : Fin T, if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) x ∂P =
      P.real Zw * (∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ)) +
      ∑ t : Fin T, ∫ ω in Zw, (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) ∂P := by
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _).integrableOn hint_E.integrableOn,
        setIntegral_const, smul_eq_mul,
        integral_finsetSum (f := fun t ω => if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) _ fun t _ => (Integrable.of_bound
          (Measurable.ite (hmeas_E t) measurable_const measurable_const).aestronglyMeasurable 1
          (ae_of_all _ fun ω => by split_ifs <;> norm_num)).integrableOn]
  rw [hadd_rw] at hstep
  have hE_sum : (∑ t : Fin T, ∫ ω in Zw, (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) ∂P) ≤
      4 * ((N : ℝ) - 1) * P.real Zw := by
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
    have h1 : ∀ t : Fin T, (∫ ω in Zw, (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) ∂P) =
        P.real ((tsEventE (by omega) le_rfl μ t)ᶜ ∩ Zw) := fun t => by
      have : (fun ω : tsSpace N T T => if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) =
          ((tsEventE (by omega) le_rfl μ t)ᶜ).indicator (fun _ => (1 : ℝ)) := by ext ω; simp [Set.indicator]
      rw [this, setIntegral_indicator (hmeas_E t), setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
    simp_rw [h1]
    calc _ ≤ ∑ _t : Fin T, (4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2) * P.real Zw :=
          Finset.sum_le_sum fun t _ => hEz t
      _ = (T : ℝ) * ((4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2) * P.real Zw) := by simp
      _ = 4 * ((N : ℝ) - 1) / (T : ℝ) * P.real Zw := by field_simp
      _ ≤ 4 * ((N : ℝ) - 1) * P.real Zw := by
          have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have : 4 * ((N : ℝ) - 1) / (T : ℝ) ≤ 4 * ((N : ℝ) - 1) :=
            div_le_self (by linarith) (by exact_mod_cast hT)
          nlinarith
  linarith

-- General stopping-time bound on Zw = {ω | ω.1 0 = w} for both tsV j ℓ a (Theorem 2) and |I_j(ℓ)| (Remark 1)
private lemma ts_sat_interval_cond_z0 {N T : ℕ} (hN : 2 ≤ N)
    (μ : Fin N → unitInterval)
    (hgap : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (j ℓ : ℕ) (hjT : j < T) (w : Fin T → Bool) (y : ℝ)
    (pred : Fin T → tsSpace N T T → Prop)
    (hpred_meas : ∀ t : Fin T, MeasurableSet {ω | pred t ω})
    (hpred_dep : ∀ t : Fin T, ∀ ω ω' : tsSpace N T T, ω.1 = ω'.1 →
      (∀ r : Fin T, r.val < t.val → ω.2 r = ω'.2 r) → (pred t ω ↔ pred t ω'))
    (hpred_all : ∀ t : Fin T, ∀ ω : tsSpace N T T, pred t ω →
      ∀ i : Fin N, tsInSaturated (by omega) le_rfl μ ω t.val i →
        (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ y)
    (hpred_mono : ∀ (t₁ t₂ t₃ : Fin T) (ω : tsSpace N T T),
      t₁.val < t₂.val → t₂.val < t₃.val →
      (tsInInterval (by omega) ω j t₁ ∧ ¬ tsEventM (by omega) μ ω t₁ ∧
        tsMCountBefore (by omega) μ ω j t₁ = ℓ ∧ pred t₁ ω) →
      (tsInInterval (by omega) ω j t₃ ∧ ¬ tsEventM (by omega) μ ω t₃ ∧
        tsMCountBefore (by omega) μ ω j t₃ = ℓ ∧ pred t₃ ω) →
      pred t₂ ω) :
    let P := tsMeasure N T T μ
    let Zw : Set (tsSpace N T T) := {ω | ω.1 ⟨0, by omega⟩ = w}
    let sw := ∑ m ∈ Finset.range j, if hm : m < T then (if w ⟨m, hm⟩ then 1 else 0) else 0
    let cnt : tsSpace N T T → ℕ := fun ω =>
      letI := Classical.propDecidable
      ((Finset.univ : Finset (Fin T)).filter (fun t =>
        tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
        tsMCountBefore (by omega) μ ω j t = ℓ ∧ pred t ω)).card
    (∫ ω in Zw, (cnt ω : ℝ) ∂P) ≤
      P.real (Zw ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) * geomTrialsTruncExp j sw y T := by
  intro P Zw sw cnt
  classical
  let inC : Fin T → tsSpace N T T → Prop := fun t ω =>
    tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
    tsMCountBefore (by omega) μ ω j t = ℓ ∧ pred t ω
  have hZw_meas : MeasurableSet Zw := by
    change MeasurableSet ((fun ω : tsSpace N T T => ω.1 ⟨0, by omega⟩) ⁻¹' {w})
    exact ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).comp measurable_fst) (measurableSet_singleton w)
  have hcnt_meas : Measurable cnt := by
    have heq : cnt = fun ω => ∑ t : Fin T, if inC t ω then 1 else 0 := by
      ext ω; dsimp only [cnt]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
    rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite ?_ measurable_const measurable_const
    exact (measurable_tsInInterval (by omega) j t).inter
      ((measurable_tsEventM (by omega) μ t).compl.inter
        ((measurable_tsMCountBefore (by omega) μ j t (measurableSet_singleton ℓ)).inter (hpred_meas t)))
  have hLHS : (∫ ω in Zw, (cnt ω : ℝ) ∂P) =
      ∑ m ∈ Finset.range T, P.real (Zw ∩ {ω | m < cnt ω}) := by
    have hpw : ∀ ω, (cnt ω : ℝ) = ∑ m ∈ Finset.range T, if m < cnt ω then (1 : ℝ) else 0 := fun ω => by
      have hle : cnt ω ≤ T := (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
      rw [Finset.sum_boole]
      have hf : (Finset.range T).filter (fun m => m < cnt ω) = Finset.range (cnt ω) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hf, Finset.card_range]
    simp_rw [hpw]
    rw [integral_finsetSum _ fun m _ =>
      (Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const hcnt_meas)
        measurable_const measurable_const).aestronglyMeasurable 1
        (ae_of_all _ fun ω => by split_ifs <;> simp)).integrableOn]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (fun ω => if m < cnt ω then (1 : ℝ) else 0) =
        ({ω | m < cnt ω}).indicator (fun _ => (1 : ℝ)) := by ext ω; simp [Set.indicator]
    rw [this, setIntegral_indicator (measurableSet_lt measurable_const hcnt_meas),
        setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
  have hsw_le : sw ≤ j := by
    dsimp [sw]
    exact (Finset.sum_le_sum fun m _ => show (if hm : m < T then (if w ⟨m, hm⟩ then 1 else 0) else 0) ≤ 1 by
      split_ifs <;> omega).trans_eq (by simp)
  rw [hLHS]
  calc ∑ m ∈ Finset.range T, P.real (Zw ∩ {ω | m < cnt ω})
      ≤ ∑ m ∈ Finset.range T,
          P.real (Zw ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) *
            (betaCDF (sw + 1) (j - sw + 1) y) ^ (m + 1) := by
        refine Finset.sum_le_sum fun m _ => ?_
        let pre : Fin T → Set (tsSpace N T T) := fun t₁ =>
          {ω | ω ∈ Zw ∧ tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t₁.val = j ∧
               tsMCountBefore (by omega) μ ω j t₁ = ℓ ∧ pred t₁ ω ∧
               ∀ t : Fin T, t.val < t₁.val → ¬ inC t ω}
        have hpre_meas : ∀ t₁ : Fin T, MeasurableSet (pre t₁) := fun t₁ => by
          rw [show pre t₁ = Zw ∩
            ({ω | tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t₁.val = j} ∩
              ({ω | tsMCountBefore (by omega) μ ω j t₁ = ℓ} ∩
                ({ω | pred t₁ ω} ∩ ⋂ t : Fin T, {ω | t.val < t₁.val → ¬ inC t ω}))) by
            ext ω; simp only [pre, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, and_assoc]]
          exact hZw_meas.inter ((measurable_tsPlaysAt (by omega) le_rfl ⟨0, by omega⟩ t₁.val (measurableSet_singleton j)).inter
            ((measurable_tsMCountBefore (by omega) μ j t₁ (measurableSet_singleton ℓ)).inter
              ((hpred_meas t₁).inter (MeasurableSet.iInter fun (t : Fin T) => by
                by_cases ht : t.val < t₁.val
                · simp only [ht, forall_true_left]
                  exact ((measurable_tsInInterval (by omega) j t).inter
                    ((measurable_tsEventM (by omega) μ t).compl.inter
                      ((measurable_tsMCountBefore (by omega) μ j t (measurableSet_singleton ℓ)).inter (hpred_meas t)))).compl
                · simp [ht]))))
        have hpre_dep : ∀ t₁ : Fin T, ∀ ω ω' : tsSpace N T T, ω.1 = ω'.1 →
            (∀ t : Fin T, t.val < t₁.val → ω.2 t = ω'.2 t) → (ω ∈ pre t₁ ↔ ω' ∈ pre t₁) := by
          intro t₁ ω ω' hz hu
          have hst : ∀ k ≤ t₁.val, tsStateAt (by omega) le_rfl ω k = tsStateAt (by omega) le_rfl ω' k :=
            fun k hk => tsStateAt_congr_beta (by omega) le_rfl hz k (fun r hr => hu r (by omega))
          have hmc : ∀ t : Fin T, t.val ≤ t₁.val →
              tsMCountBefore (by omega) μ ω j t = tsMCountBefore (by omega) μ ω' j t := fun t ht => by
            unfold tsMCountBefore; congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hcon : ∀ (h : s.val < t.val),
                (tsInInterval (by omega) ω j s ∧ tsEventM (by omega) μ ω s) ↔
                (tsInInterval (by omega) ω' j s ∧ tsEventM (by omega) μ ω' s) := fun h => by
              have hss := hst s.val (by omega)
              have hθ : tsThetaAt (by omega) le_rfl ω ⟨0, by omega⟩ s = tsThetaAt (by omega) le_rfl ω' ⟨0, by omega⟩ s := by
                simp only [tsThetaAt, hss, hu s (by omega)]
              have ha : tsArmAt (by omega) le_rfl ω s = tsArmAt (by omega) le_rfl ω' s := by
                unfold tsArmAt tsChoose; rw [hss, hu s (by omega)]
              unfold tsInInterval tsEventM tsInSaturated tsPlaysAt tsSuccAt tsFailAt
              simp only [hss, ha, hθ]
            exact ⟨fun ⟨hs, h1, h2⟩ => ⟨hs, (hcon hs).mp ⟨h1, h2⟩⟩,
                   fun ⟨hs, h1, h2⟩ => ⟨hs, (hcon hs).mpr ⟨h1, h2⟩⟩⟩
          have hprev : ∀ t : Fin T, t.val < t₁.val → (inC t ω ↔ inC t ω') := fun t ht => by
            have hss := hst t.val (le_of_lt ht)
            have hθ : tsThetaAt (by omega) le_rfl ω ⟨0, by omega⟩ t = tsThetaAt (by omega) le_rfl ω' ⟨0, by omega⟩ t := by
              simp only [tsThetaAt, hss, hu t ht]
            have ha : tsArmAt (by omega) le_rfl ω t = tsArmAt (by omega) le_rfl ω' t := by
              unfold tsArmAt tsChoose; rw [hss, hu t ht]
            have hmc_t := hmc t (le_of_lt ht)
            have hp_t := hpred_dep t ω ω' hz (fun r hr => hu r (by omega))
            unfold inC tsInInterval tsEventM tsInSaturated tsPlaysAt tsSuccAt tsFailAt
            simp only [hss, ha, hθ, hmc_t, hp_t]
          have hZ : ω ∈ Zw ↔ ω' ∈ Zw := by simp [Zw, hz]
          have hpl : tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ t₁.val =
              tsPlaysAt (by omega) le_rfl ω' ⟨0, by omega⟩ t₁.val := by
            simp only [tsPlaysAt, tsSuccAt, tsFailAt, hst t₁.val le_rfl]
          simp only [pre, Set.mem_setOf_eq, hZ, hpl, hmc t₁ le_rfl, hpred_dep t₁ ω ω' hz hu]
          exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
            and_congr_right fun _ => forall_congr' fun t => imp_congr_right fun ht => not_congr (hprev t ht)
        have hpre_disj : ((Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T) : Set (Fin T)).PairwiseDisjoint pre := by
          intro t₁ _ t₂ _ hne
          have haux : ∀ u v : Fin T, u.val < v.val → Disjoint (pre u) (pre v) := by
            intro u v huv; rw [Set.disjoint_left]; intro ω hu hv
            have hnot0 : tsArmAt (by omega) le_rfl ω u ≠ ⟨0, by omega⟩ := by
              intro h0; have hs := tsPlaysAt_step (by omega) le_rfl ω ⟨0, by omega⟩ u
              rw [if_pos h0, hu.2.1] at hs
              have hm := tsPlaysAt_mono (by omega) le_rfl ω ⟨0, by omega⟩ (show u.val + 1 ≤ v.val by omega)
              have hv1 := hv.2.1; omega
            by_cases hM : tsEventM (by omega) μ ω u
            · have hlt : tsMCountBefore (by omega) μ ω j u < tsMCountBefore (by omega) μ ω j v := by
                unfold tsMCountBefore
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact ⟨by omega, hr.2⟩,
                  fun heq => by
                    have hmem : u ∈ (Finset.univ : Finset (Fin T)).filter
                        (fun r => r.val < v.val ∧ tsInInterval (by omega) ω j r ∧ tsEventM (by omega) μ ω r) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, ⟨hu.2.1, hnot0⟩, hM⟩
                    have hmem' : u ∈ (Finset.univ : Finset (Fin T)).filter
                        (fun r => r.val < u.val ∧ tsInInterval (by omega) ω j r ∧ tsEventM (by omega) μ ω r) := by
                      have : (Finset.univ : Finset (Fin T)).filter
                          (fun r => r.val < u.val ∧ tsInInterval (by omega) ω j r ∧ tsEventM (by omega) μ ω r) =
                          (Finset.univ : Finset (Fin T)).filter
                          (fun r => r.val < v.val ∧ tsInInterval (by omega) ω j r ∧ tsEventM (by omega) μ ω r) := by
                        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp heq r
                      exact this ▸ hmem
                    exact absurd (Finset.mem_filter.mp hmem').2.1 (lt_irrefl _)⟩)
              have hmu := hu.2.2.1; have hmv := hv.2.2.1; omega
            · exact hv.2.2.2.2 u huv ⟨⟨hu.2.1, hnot0⟩, hM, hu.2.2.1, hu.2.2.2.1⟩
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
          · exact haux t₁ t₂ h
          · exact (haux t₂ t₁ h).symm
        have hsub_m : Zw ∩ {ω | m < cnt ω} ⊆
            ⋃ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
              pre t₁ ∩ {ω | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
                ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩ ⟨sw, by omega⟩ ⟨j - sw, by omega⟩ ≤ y} := by
          intro ω ⟨hZ, hgt⟩
          let Cset := (Finset.univ : Finset (Fin T)).filter (fun t => inC t ω)
          have hCcard : m + 1 ≤ Cset.card := by
            have hlt : m < cnt ω := hgt
            have heqC : cnt ω = Cset.card := by dsimp only [cnt]; congr 1; ext t; simp [Cset, inC]
            omega
          have hCne : Cset.Nonempty := Finset.card_pos.mp (by omega)
          set t₁ := Cset.min' hCne; set t₃ := Cset.max' hCne
          have ht₁C : inC t₁ ω := (Finset.mem_filter.mp (Finset.min'_mem Cset hCne)).2
          have ht₃C : inC t₃ ω := (Finset.mem_filter.mp (Finset.max'_mem Cset hCne)).2
          have ht13 : t₁.val ≤ t₃.val := Finset.min'_le Cset t₃ (Finset.max'_mem Cset hCne)
          have hspan : t₁.val + m ≤ t₃.val := by
            have hc := Finset.card_le_card (s := Cset) (t := Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val))
              (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.min'_le Cset t ht, Finset.le_max' Cset t ht⟩)
            have he : (Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val)).card =
                t₃.val - t₁.val + 1 := by
              have := Finset.card_bij (s := Finset.univ.filter (fun t : Fin T => t₁.val ≤ t.val ∧ t.val ≤ t₃.val))
                (t := Finset.Icc t₁.val t₃.val) (fun t _ => t.val)
                (fun t ht => Finset.mem_Icc.mpr (Finset.mem_filter.mp ht).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun k hk => ⟨⟨k, by have := (Finset.mem_Icc.mp hk).2; have := t₃.isLt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hk⟩, rfl⟩)
              rw [this, Nat.card_Icc]; omega
            omega
          refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := t₃.isLt; omega⟩)
            ⟨⟨hZ, ht₁C.1.1, ht₁C.2.2.1, ht₁C.2.2.2, fun t ht htc => by
                have := Finset.min'_le Cset t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc⟩); omega⟩, ?_⟩
          intro ht₁m r
          have hr_lt := r.isLt
          have htr_lt_T : t₁.val + r.val < T := by omega
          have htr_le_t3 : t₁.val + r.val ≤ t₃.val := by omega
          set tr : Fin T := ⟨t₁.val + r.val, htr_lt_T⟩
          have htrC : inC tr ω := by
            by_cases hr0 : r.val = 0
            · have : tr = t₁ := Fin.ext (by dsimp [tr]; omega); rw [this]; exact ht₁C
            · by_cases hre : tr.val = t₃.val
              · have : tr = t₃ := Fin.ext hre; rw [this]; exact ht₃C
              · have hlt1 : t₁.val < tr.val := by dsimp [tr]; omega
                have hlt3 : tr.val < t₃.val := by dsimp [tr] at hre ⊢; omega
                have hk : tsPlaysAt (by omega) le_rfl ω ⟨0, by omega⟩ tr.val = j := by
                  have m1 := tsPlaysAt_mono (by omega) le_rfl ω ⟨0, by omega⟩ (le_of_lt hlt1)
                  have m2 := tsPlaysAt_mono (by omega) le_rfl ω ⟨0, by omega⟩ (le_of_lt hlt3)
                  linarith [ht₁C.1.1, ht₃C.1.1]
                have hn0 : tsArmAt (by omega) le_rfl ω tr ≠ ⟨0, by omega⟩ := by
                  intro h0; have hs := tsPlaysAt_step (by omega) le_rfl ω ⟨0, by omega⟩ tr
                  rw [if_pos h0, hk] at hs
                  have m2 := tsPlaysAt_mono (by omega) le_rfl ω ⟨0, by omega⟩ (show tr.val + 1 ≤ t₃.val by omega)
                  have h3k := ht₃C.1.1; omega
                have hmc : tsMCountBefore (by omega) μ ω j tr = ℓ := by
                  have m1 : tsMCountBefore (by omega) μ ω j t₁ ≤ tsMCountBefore (by omega) μ ω j tr :=
                    Finset.card_le_card fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact ⟨by omega, hs.2⟩
                  have m2 : tsMCountBefore (by omega) μ ω j tr ≤ tsMCountBefore (by omega) μ ω j t₃ :=
                    Finset.card_le_card fun s hs => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact ⟨by omega, hs.2⟩
                  have h1m := ht₁C.2.2.1; have h3m := ht₃C.2.2.1; omega
                have hnm : ¬ tsEventM (by omega) μ ω tr := fun hm => by
                  have hlt : tsMCountBefore (by omega) μ ω j tr < tsMCountBefore (by omega) μ ω j t₃ := by
                    unfold tsMCountBefore
                    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun s hs => by
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; exact ⟨by omega, hs.2⟩,
                      fun heq => by
                        have hmem : tr ∈ (Finset.univ : Finset (Fin T)).filter
                            (fun s => s.val < t₃.val ∧ tsInInterval (by omega) ω j s ∧ tsEventM (by omega) μ ω s) :=
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt3, ⟨hk, hn0⟩, hm⟩
                        have hmem' : tr ∈ (Finset.univ : Finset (Fin T)).filter
                            (fun s => s.val < tr.val ∧ tsInInterval (by omega) ω j s ∧ tsEventM (by omega) μ ω s) := by
                          have : (Finset.univ : Finset (Fin T)).filter
                              (fun s => s.val < tr.val ∧ tsInInterval (by omega) ω j s ∧ tsEventM (by omega) μ ω s) =
                              (Finset.univ : Finset (Fin T)).filter
                              (fun s => s.val < t₃.val ∧ tsInInterval (by omega) ω j s ∧ tsEventM (by omega) μ ω s) := by
                            ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using Finset.ext_iff.mp heq s
                          exact this ▸ hmem
                        exact absurd (Finset.mem_filter.mp hmem').2.1 (lt_irrefl _)⟩)
                  have h3m := ht₃C.2.2.1; omega
                exact ⟨⟨hk, hn0⟩, hnm, hmc, hpred_mono t₁ tr t₃ ω hlt1 hlt3 ht₁C ht₃C⟩
          have hnotM := htrC.2.1; unfold tsEventM at hnotM; push_neg at hnotM
          rcases hnotM with ⟨i, hi_sat, hθ_le⟩
          have hS_eq : tsSuccAt (by omega) le_rfl ω ⟨0, by omega⟩ tr.val = sw := by
            rw [tsSuccAt_eq_tape_sum (by omega) le_rfl ω ⟨0, by omega⟩ tr.val (le_of_lt htr_lt_T),
                htrC.1.1, show ω.1 ⟨0, by omega⟩ = w from hZ]
          have hF_eq : tsFailAt (by omega) le_rfl ω ⟨0, by omega⟩ tr.val = j - sw := by
            have hp : tsSuccAt (by omega) le_rfl ω ⟨0, by omega⟩ tr.val +
                tsFailAt (by omega) le_rfl ω ⟨0, by omega⟩ tr.val = j := htrC.1.1
            omega
          have hθ_eq : tsThetaAt (by omega) le_rfl ω ⟨0, by omega⟩ tr =
              ω.2 tr ⟨0, by omega⟩ ⟨sw, by omega⟩ ⟨j - sw, by omega⟩ := by
            unfold tsThetaAt
            have h1 : min (tsSuccAt (by omega) le_rfl ω ⟨0, by omega⟩ tr.val) T = sw := by
              rw [hS_eq]; exact Nat.min_eq_left (by omega)
            have h2 : min (tsFailAt (by omega) le_rfl ω ⟨0, by omega⟩ tr.val) T = j - sw := by
              rw [hF_eq]; exact Nat.min_eq_left (by omega)
            exact congrArg₂ (ω.2 tr ⟨0, by omega⟩) (Fin.ext h1) (Fin.ext h2)
          rw [← hθ_eq]
          linarith [hpred_all tr ω htrC.2.2.2 i hi_sat]
        calc P.real (Zw ∩ {ω | m < cnt ω})
            ≤ ∑ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
                P.real (pre t₁ ∩ {ω | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
                  ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩ ⟨sw, by omega⟩ ⟨j - sw, by omega⟩ ≤ y}) :=
              (measureReal_mono hsub_m (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
          _ = P.real (⋃ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T), pre t₁) *
                (betaCDF (sw + 1) (j - sw + 1) y) ^ (m + 1) := by
              trans ∑ t₁ ∈ (Finset.univ : Finset (Fin T)).filter (fun t₁ : Fin T => t₁.val + m < T),
                  P.real (pre t₁) * (betaCDF (sw + 1) (j - sw + 1) y) ^ (m + 1)
              · refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
                have htm : t₁.val + m < T := (Finset.mem_filter.mp ht₁).2
                have hset : {ω : tsSpace N T T | ∀ (_ : t₁.val + m < T) (r : Fin (m + 1)),
                    ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩ ⟨sw, by omega⟩ ⟨j - sw, by omega⟩ ≤ y} =
                    {ω : tsSpace N T T | ∀ r : Fin (m + 1),
                    ω.2 ⟨t₁.val + r.val, by omega⟩ ⟨0, by omega⟩ ⟨sw, by omega⟩ ⟨j - sw, by omega⟩ ≤ y} := by
                  ext ω; simp [htm]
                rw [hset]
                exact ts_beta_suffix_indep (by omega) μ t₁.val ⟨sw, by omega⟩ ⟨j - sw, by omega⟩ m
                  htm y (hpre_meas t₁) (hpre_dep t₁)
              · rw [← Finset.sum_mul, measureReal_biUnion_finset hpre_disj (fun t₁ _ => hpre_meas t₁)]
          _ ≤ P.real (Zw ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) *
                (betaCDF (sw + 1) (j - sw + 1) y) ^ (m + 1) := by
              refine mul_le_mul_of_nonneg_right (measureReal_mono (fun ω hω => ?_) (measure_ne_top P _))
                (pow_nonneg (betaCDF_nonneg _ _ _) _)
              rcases Set.mem_iUnion₂.mp hω with ⟨t₁, _, ht₁⟩
              refine ⟨ht₁.1, ?_⟩
              have hle : tsMCountBefore (by omega) μ ω j t₁ ≤ tsGamma (by omega) μ ω j :=
                Finset.card_le_card fun r hr => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
              exact (Nat.le_of_eq ht₁.2.2.1.symm).trans hle
    _ = P.real (Zw ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) * geomTrialsTruncExp j sw y T :=
        (Finset.mul_sum _ _ _).symm

-- === MODULE: M11_Part.lean ===
-- Shared helper: bound E[sum_{j < T} sum_{ℓ <= γ_j} cnt(j, ℓ)] via z_0 = w conditioning!
private lemma n_arm_cnt_exp_le {N T : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T)
    (μ : Fin N → unitInterval)
    (hgap : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ))
    (y : ℝ) (hy0 : 0 < y) (hyμ : y < (μ ⟨0, by omega⟩ : ℝ))
    (hΔy1 : 2 * ((μ ⟨0, by omega⟩ : ℝ) - y) ≤ 1)
    (pred : Fin T → tsSpace N T T → Prop)
    (hpred_meas : ∀ t : Fin T, MeasurableSet {ω | pred t ω})
    (hpred_dep : ∀ t : Fin T, ∀ ω ω' : tsSpace N T T, ω.1 = ω'.1 →
      (∀ r : Fin T, r.val < t.val → ω.2 r = ω'.2 r) → (pred t ω ↔ pred t ω'))
    (hpred_all : ∀ t : Fin T, ∀ ω : tsSpace N T T, pred t ω →
      ∀ i : Fin N, tsInSaturated (by omega) le_rfl μ ω t.val i →
        (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ y)
    (hpred_mono : ∀ (j ℓ : ℕ) (t₁ t₂ t₃ : Fin T) (ω : tsSpace N T T),
      t₁.val < t₂.val → t₂.val < t₃.val →
      (tsInInterval (by omega) ω j t₁ ∧ ¬ tsEventM (by omega) μ ω t₁ ∧
        tsMCountBefore (by omega) μ ω j t₁ = ℓ ∧ pred t₁ ω) →
      (tsInInterval (by omega) ω j t₃ ∧ ¬ tsEventM (by omega) μ ω t₃ ∧
        tsMCountBefore (by omega) μ ω j t₃ = ℓ ∧ pred t₃ ω) →
      pred t₂ ω) :
    let P := tsMeasure N T T μ
    let Δy := 2 * ((μ ⟨0, by omega⟩ : ℝ) - y)
    let cnt : ℕ → ℕ → tsSpace N T T → ℕ := fun j ℓ ω =>
      letI := Classical.propDecidable
      ((Finset.univ : Finset (Fin T)).filter (fun t =>
        tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
        tsMCountBefore (by omega) μ ω j t = ℓ ∧ pred t ω)).card
    let B := (∑ u ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin N),
        (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ)) + 4 * ((N : ℝ) - 1)
    (∫ ω, ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
      (cnt j ℓ ω : ℝ) ∂P) ≤
      B * (24 / Δy ^ 3 + 4 / Δy) +
      ((16 * Real.log (T : ℝ) / Δy ^ 2 + 1) * (1 + 4 / Δy) + 24 / Δy ^ 3 + 16) := by
  intro P Δy cnt B
  classical
  have hΔy : 0 < Δy := by dsimp [Δy]; linarith
  have hΔy' : (μ ⟨0, by omega⟩ : ℝ) - y = Δy / 2 := by dsimp [Δy]; ring
  have hμ1 : (μ ⟨0, by omega⟩ : ℝ) ≤ 1 := (μ ⟨0, by omega⟩).2.2
  have hy1 : y < 1 := lt_of_lt_of_le hyμ hμ1
  have h1y : Δy / 2 ≤ 1 - y := by dsimp [Δy]; linarith
  have hBnn : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (by have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith)
  have hmeas_G : ∀ j, Measurable (fun ω : tsSpace N T T => tsGamma (by omega) μ ω j) := fun j => by
    have heq : (fun ω : tsSpace N T T => tsGamma (by omega) μ ω j) =
        fun ω => ∑ t : Fin T, if tsInInterval (by omega) ω j t ∧ tsEventM (by omega) μ ω t then 1 else 0 := by
      ext ω; unfold tsGamma; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
    rw [heq]; refine Finset.measurable_sum _ fun t _ =>
      Measurable.ite ((measurable_tsInInterval (by omega) j t).inter (measurable_tsEventM (by omega) μ t))
        measurable_const measurable_const
  have hmeas_cnt : ∀ j ℓ, Measurable (fun ω : tsSpace N T T => (cnt j ℓ ω : ℝ)) := fun j ℓ => by
    refine (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp ?_
    have heq : cnt j ℓ = fun ω => ∑ t : Fin T,
        if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
           tsMCountBefore (by omega) μ ω j t = ℓ ∧ pred t ω then 1 else 0 := by
      ext ω; dsimp only [cnt]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
    rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite
      ((measurable_tsInInterval (by omega) j t).inter
        ((measurable_tsEventM (by omega) μ t).compl.inter
          ((measurable_tsMCountBefore (by omega) μ j t (measurableSet_singleton ℓ)).inter (hpred_meas t))))
      measurable_const measurable_const
  have hcnt_le_T : ∀ j ℓ ω, cnt j ℓ ω ≤ T := fun _ _ _ =>
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
  have hG_le_T : ∀ j ω, tsGamma (by omega) μ ω j ≤ T := fun _ _ =>
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
  have hcnt_zero : ∀ j ℓ ω, tsGamma (by omega) μ ω j < ℓ → cnt j ℓ ω = 0 := fun j ℓ ω hgt =>
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
      have ⟨_, _, hmc, _⟩ := (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact ht :
        tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
        tsMCountBefore (by omega) μ ω j t = ℓ ∧ pred t ω)
      have : tsMCountBefore (by omega) μ ω j t ≤ tsGamma (by omega) μ ω j :=
        Finset.card_le_card fun r hr => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
      omega)
  have hcnt_top : ∀ j ω, cnt j T ω = 0 := fun j ω =>
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
      have ⟨_, _, hmc, _⟩ := (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact ht :
        tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
        tsMCountBefore (by omega) μ ω j t = T ∧ pred t ω)
      have hlt : tsMCountBefore (by omega) μ ω j t < T := by
        unfold tsMCountBefore
        calc _ ≤ ((Finset.univ : Finset (Fin T)).erase t).card :=
              Finset.card_le_card fun r hr => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr ⊢
                exact ⟨fun h => by subst h; omega, trivial⟩
          _ = T - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          _ < T := by omega
      omega)
  have hrew_cnt : ∀ j ω,
      ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (cnt j ℓ ω : ℝ) =
      ∑ ℓ ∈ Finset.range T, (cnt j ℓ ω : ℝ) := fun j ω => by
    by_cases hlt : tsGamma (by omega) μ ω j < T
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hnot => ?_
      simp only [Finset.mem_range] at hnot; simp [hcnt_zero j ℓ ω (by omega)]
    · have heq : tsGamma (by omega) μ ω j = T := le_antisymm (hG_le_T j ω) (not_lt.mp hlt)
      rw [heq, Finset.sum_range_succ, hcnt_top j ω]; simp
  let smallSum : tsSpace N T T → ℝ := fun ω =>
    ∑ j ∈ Finset.range T, if hj : j < T then
      if tsSuccFirst (by omega) (le_of_lt hj) ω ≤ Nat.floor (y * (j : ℝ)) then
        1 / binomCDF (j + 1) y (tsSuccFirst (by omega) (le_of_lt hj) ω : ℝ) else 0 else 0
  let swOf : (Fin T → Bool) → ℕ → ℕ := fun w j =>
    ∑ m ∈ Finset.range j, if h : m < T then (if w ⟨m, h⟩ then 1 else 0) else 0
  have hpw_sw : ∀ (w : Fin T → Bool) (j : ℕ) (hj : j < T),
      geomTrialsTruncExp j (swOf w j) y T ≤
        (if swOf w j ≤ Nat.floor (y * (j : ℝ)) then 1 / binomCDF (j + 1) y (swOf w j : ℝ) else 0) + 4 / Δy := by
    intro w j hj
    have hsj : swOf w j ≤ j :=
      (Finset.sum_le_sum fun m _ => show (if h : m < T then (if w ⟨m, h⟩ then 1 else 0) else 0) ≤ 1 by
        split_ifs <;> omega).trans_eq (by simp)
    have h1 := geomTrialsTruncExp_le_inv_sub_one hsj (le_of_lt hy0) hy1 T
    split_ifs with hsm
    · linarith [show 0 ≤ 4 / Δy by positivity]
    · push_neg at hsm
      have hceil : Nat.ceil ((j : ℝ) * y) ≤ swOf w j := by
        have h2 : Nat.ceil (y * (j : ℝ)) ≤ Nat.floor (y * (j : ℝ)) + 1 :=
          Nat.ceil_le.mpr (by push_cast; linarith [Nat.lt_floor_add_one (y * (j : ℝ))])
        rw [mul_comm]; omega
      have hhalf := binomCDF_ge_half_of_ceil_le j (le_of_lt hy0) (le_of_lt hy1) hceil
      have hlb : Δy / 4 ≤ binomCDF (j + 1) y (swOf w j : ℝ) := by
        have := binomCDF_succ_ge j (le_of_lt hy0) (le_of_lt hy1) (swOf w j : ℝ); nlinarith
      have := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < Δy / 4) hlb
      linarith [show 1 / (Δy / 4) = 4 / Δy by ring]
  have hZw_bound : ∀ w : Fin T → Bool,
      let Zw : Set (tsSpace N T T) := {ω | ω.1 ⟨0, by omega⟩ = w}
      (∫ ω in Zw, ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
        (cnt j ℓ ω : ℝ) ∂P) ≤
      B * (∫ ω in Zw, (smallSum ω + 4 / Δy) ∂P) +
      P.real Zw * ∑ j ∈ Finset.range T, geomTrialsTruncExp j (swOf w j) y T := by
    intro w Zw
    have hZw_meas : MeasurableSet Zw := by
      change MeasurableSet ((fun ω : tsSpace N T T => ω.1 ⟨0, by omega⟩) ⁻¹' {w})
      exact ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).comp measurable_fst) (measurableSet_singleton w)
    by_cases hpos : P.real Zw = 0
    · have hz : P Zw = 0 := ((ENNReal.toReal_eq_zero_iff _).mp hpos).resolve_right (measure_ne_top _ _)
      rw [setIntegral_measure_zero _ hz, setIntegral_measure_zero _ hz]; simp [hpos]
    have hpos_gt : 0 < P.real Zw := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpos)
    have hG_z0 := n_arm_gamma_cond_z0_bound hN hT μ hgap w hpos_gt
    rw [div_le_iff₀ hpos_gt] at hG_z0
    have hsmall_const : Set.EqOn (fun ω => smallSum ω + 4 / Δy)
        (fun _ => (∑ j ∈ Finset.range T, if hj : j < T then
          if swOf w j ≤ Nat.floor (y * (j : ℝ)) then 1 / binomCDF (j + 1) y (swOf w j : ℝ) else 0 else 0) + 4 / Δy) Zw := by
      intro ω hω; dsimp only [smallSum]; refine congrArg (· + 4 / Δy) (Finset.sum_congr rfl fun j hj => ?_)
      have hjT : j < T := Finset.mem_range.mp hj
      simp only [dif_pos hjT]
      have hsw_eq : tsSuccFirst (by omega) (le_of_lt hjT) ω = swOf w j := by
        unfold tsSuccFirst swOf; rw [show ω.1 ⟨0, by omega⟩ = w from hω]
        exact Finset.sum_congr rfl fun m hm => by
          have hmj : m < j := Finset.mem_range.mp hm
          simp only [dif_pos hmj, dif_pos (lt_trans hmj hjT)]
      simp only [hsw_eq]
    have hpart_j : ∀ j ∈ Finset.range T,
        (∫ ω in Zw, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (cnt j ℓ ω : ℝ) ∂P) ≤
        ((∫ ω in Zw, (tsGamma (by omega) μ ω j : ℝ) ∂P) + P.real Zw) *
          geomTrialsTruncExp j (swOf w j) y T := by
      intro j hj
      have hjT : j < T := Finset.mem_range.mp hj
      simp_rw [hrew_cnt j]
      rw [integral_finsetSum _ fun ℓ _ => (Integrable.of_bound (hmeas_cnt j ℓ).aestronglyMeasurable
        (T : ℝ) (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hcnt_le_T j ℓ ω)).integrableOn]
      have hsw_eq : (∑ m ∈ Finset.range j, if hm : m < T then (if w ⟨m, hm⟩ then 1 else 0) else 0) = swOf w j := rfl
      calc ∑ ℓ ∈ Finset.range T, ∫ ω in Zw, (cnt j ℓ ω : ℝ) ∂P
          ≤ ∑ ℓ ∈ Finset.range T,
              P.real (Zw ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) * geomTrialsTruncExp j (swOf w j) y T :=
            Finset.sum_le_sum fun ℓ _ => by
              have h := ts_sat_interval_cond_z0 hN μ hgap j ℓ hjT w y pred hpred_meas hpred_dep hpred_all
                (hpred_mono j ℓ)
              simpa only [hsw_eq] using h
        _ = (∑ ℓ ∈ Finset.range T, P.real (Zw ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j})) *
              geomTrialsTruncExp j (swOf w j) y T := (Finset.sum_mul _ _ _).symm
        _ ≤ ((∫ ω in Zw, (tsGamma (by omega) μ ω j : ℝ) ∂P) + P.real Zw) *
              geomTrialsTruncExp j (swOf w j) y T := by
            refine mul_le_mul_of_nonneg_right ?_ (geomTrialsTruncExp_nonneg _ _ _ _)
            have hgam : ∑ ℓ ∈ Finset.range T, P.real (Zw ∩ {ω | ℓ ≤ tsGamma (by omega) μ ω j}) =
                ∫ ω in Zw, ∑ ℓ ∈ Finset.range T, (if ℓ ≤ tsGamma (by omega) μ ω j then (1 : ℝ) else 0) ∂P := by
              rw [integral_finsetSum _ fun ℓ _ => (Integrable.of_bound
                (Measurable.ite (measurableSet_le measurable_const (hmeas_G j)) measurable_const measurable_const).aestronglyMeasurable
                1 (ae_of_all _ fun ω => by split_ifs <;> norm_num)).integrableOn]
              refine Finset.sum_congr rfl fun ℓ _ => ?_
              have : (fun ω : tsSpace N T T => if ℓ ≤ tsGamma (by omega) μ ω j then (1 : ℝ) else 0) =
                  ({ω | ℓ ≤ tsGamma (by omega) μ ω j}).indicator (fun _ => (1 : ℝ)) := by ext ω; simp [Set.indicator]
              rw [this, setIntegral_indicator (measurableSet_le measurable_const (hmeas_G j)),
                  setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]
            rw [hgam]
            have hstep := setIntegral_mono_on
              (Integrable.of_bound (Finset.measurable_sum _ fun ℓ _ =>
                Measurable.ite (measurableSet_le measurable_const (hmeas_G j)) measurable_const measurable_const).aestronglyMeasurable
                (T : ℝ) (ae_of_all _ fun ω => by
                  have hnn : 0 ≤ ∑ ℓ ∈ Finset.range T, if ℓ ≤ tsGamma (by omega) μ ω j then (1 : ℝ) else 0 :=
                    Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
                  rw [Real.norm_of_nonneg hnn]
                  exact (Finset.sum_le_sum (g := fun _ : ℕ => (1 : ℝ)) fun _ _ => by split_ifs <;> norm_num).trans_eq (by simp))).integrableOn
              ((Integrable.of_bound (f := fun ω : tsSpace N T T => (tsGamma (by omega) μ ω j : ℝ))
                ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (hmeas_G j)).aestronglyMeasurable
                (T : ℝ) (ae_of_all _ fun ω => by
                  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hG_le_T j ω)).add
                (integrable_const (μ := P) (1 : ℝ))).integrableOn
              hZw_meas (fun ω _ => by
                change ∑ ℓ ∈ Finset.range T, (if ℓ ≤ tsGamma (by omega) μ ω j then (1 : ℝ) else 0) ≤
                  (tsGamma (by omega) μ ω j : ℝ) + 1
                rw [Finset.sum_boole]
                have hc : ((Finset.range T).filter (fun ℓ => ℓ ≤ tsGamma (by omega) μ ω j)).card ≤
                    tsGamma (by omega) μ ω j + 1 :=
                  (Finset.card_le_card fun ℓ hℓ => by simp only [Finset.mem_filter, Finset.mem_range] at hℓ ⊢; omega).trans_eq
                    (Finset.card_range _)
                exact_mod_cast hc)
            simp only [Pi.add_apply] at hstep
            rw [integral_add (Integrable.of_bound (f := fun ω : tsSpace N T T => (tsGamma (by omega) μ ω j : ℝ))
                ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (hmeas_G j)).aestronglyMeasurable
                (T : ℝ) (ae_of_all _ fun ω => by
                  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hG_le_T j ω)).integrableOn
                (integrable_const (1 : ℝ)).integrableOn,
                setIntegral_const, smul_eq_mul, mul_one] at hstep
            exact hstep
    rw [integral_finsetSum _ fun j _ => (by
      simp_rw [hrew_cnt j]
      exact (integrable_finsetSum _ fun ℓ _ => Integrable.of_bound (hmeas_cnt j ℓ).aestronglyMeasurable
        (T : ℝ) (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hcnt_le_T j ℓ ω)).integrableOn)]
    set Mval := (∑ j ∈ Finset.range T, if hj : j < T then
      if swOf w j ≤ Nat.floor (y * (j : ℝ)) then 1 / binomCDF (j + 1) y (swOf w j : ℝ) else 0 else 0) + 4 / Δy
    have hMval_nn : 0 ≤ Mval := add_nonneg (Finset.sum_nonneg fun _ _ => by
      split_ifs; exact div_nonneg zero_le_one (binomCDF_nonneg _ (le_of_lt hy0) (le_of_lt hy1) _); exact le_rfl; exact le_rfl) (by positivity)
    have hG_int : ∀ j, IntegrableOn (fun ω : tsSpace N T T => (tsGamma (by omega) μ ω j : ℝ)) Zw P := fun j =>
      (Integrable.of_bound (f := fun ω : tsSpace N T T => (tsGamma (by omega) μ ω j : ℝ))
        ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (hmeas_G j)).aestronglyMeasurable
        (T : ℝ) (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hG_le_T j ω)).integrableOn
    calc ∑ j ∈ Finset.range T, ∫ ω in Zw, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (cnt j ℓ ω : ℝ) ∂P
        ≤ ∑ j ∈ Finset.range T,
            ((∫ ω in Zw, (tsGamma (by omega) μ ω j : ℝ) ∂P) + P.real Zw) * geomTrialsTruncExp j (swOf w j) y T :=
          Finset.sum_le_sum hpart_j
      _ = (∑ j ∈ Finset.range T, (∫ ω in Zw, (tsGamma (by omega) μ ω j : ℝ) ∂P) * geomTrialsTruncExp j (swOf w j) y T) +
          P.real Zw * ∑ j ∈ Finset.range T, geomTrialsTruncExp j (swOf w j) y T := by
          simp_rw [add_mul]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ j ∈ Finset.range T, (∫ ω in Zw, (tsGamma (by omega) μ ω j : ℝ) ∂P) * Mval) +
          P.real Zw * ∑ j ∈ Finset.range T, geomTrialsTruncExp j (swOf w j) y T := by
          refine add_le_add_left (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_
            (setIntegral_nonneg (hZw_meas) fun _ _ => Nat.cast_nonneg _)) _
          have hjT : j < T := Finset.mem_range.mp hj
          refine (hpw_sw w j hjT).trans ?_
          have := Finset.single_le_sum (s := Finset.range T)
            (f := fun k => if hk : k < T then if swOf w k ≤ Nat.floor (y * (k : ℝ))
              then 1 / binomCDF (k + 1) y (swOf w k : ℝ) else 0 else 0)
            (fun k _ => by split_ifs; exact div_nonneg zero_le_one (binomCDF_nonneg _ (le_of_lt hy0) (le_of_lt hy1) _); exact le_rfl; exact le_rfl)
            (Finset.mem_range.mpr hjT)
          simp only [dif_pos hjT] at this; linarith
      _ = (∫ ω in Zw, ∑ j ∈ Finset.range T, (tsGamma (by omega) μ ω j : ℝ) ∂P) * Mval +
          P.real Zw * ∑ j ∈ Finset.range T, geomTrialsTruncExp j (swOf w j) y T := by
          rw [← Finset.sum_mul, ← integral_finsetSum _ fun j _ => hG_int j]
      _ ≤ (B * P.real Zw) * Mval + P.real Zw * ∑ j ∈ Finset.range T, geomTrialsTruncExp j (swOf w j) y T :=
          add_le_add_left (mul_le_mul_of_nonneg_right hG_z0 hMval_nn) _
      _ = B * (∫ ω in Zw, (smallSum ω + 4 / Δy) ∂P) +
          P.real Zw * ∑ j ∈ Finset.range T, geomTrialsTruncExp j (swOf w j) y T := by
          rw [setIntegral_congr_fun hZw_meas hsmall_const, setIntegral_const, smul_eq_mul]; ring
  -- Sum hZw_bound over all w : Fin T → Bool!
  have hpart_w : (Set.univ : Set (tsSpace N T T)) = ⋃ w : Fin T → Bool, {ω | ω.1 ⟨0, by omega⟩ = w} := by
    ext ω; simp
  have hdisj_w : (Set.univ : Set (Fin T → Bool)).PairwiseDisjoint (fun w => {ω : tsSpace N T T | ω.1 ⟨0, by omega⟩ = w}) :=
    fun w₁ _ w₂ _ hne => Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
  have hmeas_w : ∀ w : Fin T → Bool, MeasurableSet {ω : tsSpace N T T | ω.1 ⟨0, by omega⟩ = w} := fun w => by
    change MeasurableSet ((fun ω : tsSpace N T T => ω.1 ⟨0, by omega⟩) ⁻¹' {w})
    exact ((measurable_pi_apply (⟨0, by omega⟩ : Fin N)).comp measurable_fst) (measurableSet_singleton w)
  have hint_lhs : Integrable (fun ω => ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
      (cnt j ℓ ω : ℝ)) P :=
    integrable_finsetSum _ fun j _ => by
      simp_rw [hrew_cnt j]
      exact integrable_finsetSum _ fun ℓ _ => Integrable.of_bound (hmeas_cnt j ℓ).aestronglyMeasurable
        (T : ℝ) (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hcnt_le_T j ℓ ω)
  have hint_small : Integrable smallSum P :=
    integrable_finsetSum _ fun j _ => by
      by_cases hj : j < T
      · simp only [dif_pos hj]
        refine Integrable.of_bound
          ((measurable_from_top (f := fun s : ℕ =>
            if s ≤ Nat.floor (y * (j : ℝ)) then 1 / binomCDF (j + 1) y (s : ℝ) else 0)).comp
            (measurable_tsSuccFirst (by omega) (le_of_lt hj))).aestronglyMeasurable
          (1 / (1 - y) ^ (j + 1)) (ae_of_all _ fun ω => by
            change ‖if tsSuccFirst (by omega) (le_of_lt hj) ω ≤ Nat.floor (y * (j : ℝ))
              then 1 / binomCDF (j + 1) y (tsSuccFirst (by omega) (le_of_lt hj) ω : ℝ) else 0‖ ≤ _
            split_ifs
            · rw [Real.norm_of_nonneg (div_nonneg zero_le_one (binomCDF_nonneg _ (le_of_lt hy0) (le_of_lt hy1) _))]
              have hlb : (1 - y) ^ (j + 1) ≤ binomCDF (j + 1) y (tsSuccFirst (by omega) (le_of_lt hj) ω : ℝ) := by
                unfold binomCDF
                have := Finset.single_le_sum (fun k _ => binomPMF_nonneg (j + 1) (le_of_lt hy0) (le_of_lt hy1) k)
                  (by simp [Nat.cast_nonneg] : (0 : ℕ) ∈ (Finset.range (j + 2)).filter
                    (fun k : ℕ => (k : ℝ) ≤ (tsSuccFirst (by omega) (le_of_lt hj) ω : ℝ)))
                simpa [binomPMF] using this
              exact div_le_div_of_nonneg_left zero_le_one (pow_pos (sub_pos.mpr hy1) _) hlb
            · simp; positivity)
      · simp [dif_neg hj]
  have hsum_all : (∫ ω, ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
        (cnt j ℓ ω : ℝ) ∂P) ≤
      B * ((∫ ω, smallSum ω ∂P) + 4 / Δy) +
      ∑ j ∈ Finset.range T, avgGeomTruncExp j (μ ⟨0, by omega⟩ : ℝ) y T := by
    have hsplit_l : (∫ ω, ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (cnt j ℓ ω : ℝ) ∂P) =
        ∑ w : Fin T → Bool, ∫ ω in {ω | ω.1 ⟨0, by omega⟩ = w},
          ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (cnt j ℓ ω : ℝ) ∂P := by
      have hpw_u : (Set.univ : Set (tsSpace N T T)) = ⋃ w ∈ (Finset.univ : Finset (Fin T → Bool)), {ω | ω.1 ⟨0, by omega⟩ = w} := by
        ext ω; simp
      rw [← setIntegral_univ, hpw_u, integral_biUnion_finset Finset.univ
        (fun w _ => hmeas_w w) (fun w₁ _ w₂ _ hne => hdisj_w (Set.mem_univ _) (Set.mem_univ _) hne)
        (fun _ _ => hint_lhs.integrableOn)]
    have hsplit_s : (∫ ω, (smallSum ω + 4 / Δy) ∂P) =
        ∑ w : Fin T → Bool, ∫ ω in {ω | ω.1 ⟨0, by omega⟩ = w}, (smallSum ω + 4 / Δy) ∂P := by
      have hpw_u : (Set.univ : Set (tsSpace N T T)) = ⋃ w ∈ (Finset.univ : Finset (Fin T → Bool)), {ω | ω.1 ⟨0, by omega⟩ = w} := by
        ext ω; simp
      rw [← setIntegral_univ, hpw_u, integral_biUnion_finset (f := fun ω => smallSum ω + 4 / Δy) Finset.univ
        (fun w _ => hmeas_w w) (fun w₁ _ w₂ _ hne => hdisj_w (Set.mem_univ _) (Set.mem_univ _) hne)
        (fun _ _ => (hint_small.add (integrable_const _)).integrableOn)]
    have hsplit_avg : ∑ w : Fin T → Bool, P.real {ω | ω.1 ⟨0, by omega⟩ = w} *
          ∑ j ∈ Finset.range T, geomTrialsTruncExp j (swOf w j) y T =
        ∑ j ∈ Finset.range T, avgGeomTruncExp j (μ ⟨0, by omega⟩ : ℝ) y T := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjT : j < T := Finset.mem_range.mp hj
      have heq_f : ∀ w : Fin T → Bool, swOf w j =
          ∑ m ∈ Finset.range j, if hm : m < T then (if w ⟨m, hm⟩ then 1 else 0) else 0 := fun _ => rfl
      unfold avgGeomTruncExp
      calc ∑ w : Fin T → Bool, P.real {ω | ω.1 ⟨0, by omega⟩ = w} * geomTrialsTruncExp j (swOf w j) y T
          = ∑ s ∈ Finset.range (j + 1),
              (∑ w ∈ Finset.univ.filter (fun w : Fin T → Bool => swOf w j = s),
                P.real {ω | ω.1 ⟨0, by omega⟩ = w}) * geomTrialsTruncExp j s y T := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := fun w : Fin T → Bool => swOf w j)
              (t := Finset.range (j + 1)) (fun w _ => Finset.mem_range.mpr
                ((Finset.sum_le_sum fun m _ => show (if h : m < T then (if w ⟨m, h⟩ then 1 else 0) else 0) ≤ 1 by
                  split_ifs <;> omega).trans_lt (by simp)))]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        _ = ∑ s ∈ Finset.range (j + 1), binomPMF j (μ ⟨0, by omega⟩ : ℝ) s * geomTrialsTruncExp j s y T := by
            refine Finset.sum_congr rfl fun s _ => ?_; congr 1
            have hu : (⋃ w ∈ Finset.univ.filter (fun w : Fin T → Bool => swOf w j = s),
                {ω : tsSpace N T T | ω.1 ⟨0, by omega⟩ = w}) =
                {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} := by
              ext ω; simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
              have hsw_ω : tsSuccFirst (by omega) (le_of_lt hjT) ω = swOf (ω.1 ⟨0, by omega⟩) j := by
                unfold tsSuccFirst swOf
                exact Finset.sum_congr rfl fun m hm => by
                  have hmj : m < j := Finset.mem_range.mp hm
                  simp only [dif_pos hmj, dif_pos (lt_trans hmj hjT)]
              exact ⟨fun ⟨w, hw, heq⟩ => by rw [hsw_ω, heq, hw],
                     fun h => ⟨ω.1 ⟨0, by omega⟩, by rw [← hsw_ω]; exact h, rfl⟩⟩
            have hdisj_f : ((Finset.univ.filter (fun w : Fin T → Bool => swOf w j = s)) : Set (Fin T → Bool)).PairwiseDisjoint
                (fun w => {ω : tsSpace N T T | ω.1 ⟨0, by omega⟩ = w}) := by
              intro w₁ _ w₂ _ hne; show Disjoint _ _
              exact Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
            rw [← measureReal_biUnion_finset hdisj_f (fun w _ => hmeas_w w),
                hu, tsSuccFirst_prob_eq (by omega) μ j s (le_of_lt hjT) (le_of_lt hjT)]
    rw [hsplit_l]
    calc _ ≤ ∑ w : Fin T → Bool,
            (B * (∫ ω in {ω | ω.1 ⟨0, by omega⟩ = w}, (smallSum ω + 4 / Δy) ∂P) +
             P.real {ω | ω.1 ⟨0, by omega⟩ = w} * ∑ j ∈ Finset.range T, geomTrialsTruncExp j (swOf w j) y T) :=
          Finset.sum_le_sum fun w _ => hZw_bound w
      _ = B * ((∫ ω, smallSum ω ∂P) + 4 / Δy) +
          ∑ j ∈ Finset.range T, avgGeomTruncExp j (μ ⟨0, by omega⟩ : ℝ) y T := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hsplit_s, hsplit_avg,
              integral_add hint_small (integrable_const _), integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul]
  have hsmall_exp : (∫ ω, smallSum ω ∂P) ≤ 24 / Δy ^ 3 := by
    unfold smallSum
    rw [integral_finsetSum _ fun j _ => by
      by_cases hj : j < T
      · simp only [dif_pos hj]
        refine Integrable.of_bound
          ((measurable_from_top (f := fun s : ℕ =>
            if s ≤ Nat.floor (y * (j : ℝ)) then 1 / binomCDF (j + 1) y (s : ℝ) else 0)).comp
            (measurable_tsSuccFirst (by omega) (le_of_lt hj))).aestronglyMeasurable
          (1 / (1 - y) ^ (j + 1)) (ae_of_all _ fun ω => by
            change ‖if tsSuccFirst (by omega) (le_of_lt hj) ω ≤ Nat.floor (y * (j : ℝ))
              then 1 / binomCDF (j + 1) y (tsSuccFirst (by omega) (le_of_lt hj) ω : ℝ) else 0‖ ≤ _
            split_ifs
            · rw [Real.norm_of_nonneg (div_nonneg zero_le_one (binomCDF_nonneg _ (le_of_lt hy0) (le_of_lt hy1) _))]
              have hlb : (1 - y) ^ (j + 1) ≤ binomCDF (j + 1) y (tsSuccFirst (by omega) (le_of_lt hj) ω : ℝ) := by
                unfold binomCDF
                have := Finset.single_le_sum (fun k _ => binomPMF_nonneg (j + 1) (le_of_lt hy0) (le_of_lt hy1) k)
                  (by simp [Nat.cast_nonneg] : (0 : ℕ) ∈ (Finset.range (j + 2)).filter
                    (fun k : ℕ => (k : ℝ) ≤ (tsSuccFirst (by omega) (le_of_lt hj) ω : ℝ)))
                simpa [binomPMF] using this
              exact div_le_div_of_nonneg_left zero_le_one (pow_pos (sub_pos.mpr hy1) _) hlb
            · simp; positivity)
      · simp [dif_neg hj]]
    have hterm_j : ∀ j ∈ Finset.range T,
        (∫ ω, (if hj : j < T then if tsSuccFirst (by omega) (le_of_lt hj) ω ≤ Nat.floor (y * (j : ℝ)) then
          1 / binomCDF (j + 1) y (tsSuccFirst (by omega) (le_of_lt hj) ω : ℝ) else 0 else 0) ∂P) =
        ∑ s ∈ (Finset.range (j + 1)).filter (fun s => s ≤ Nat.floor (y * (j : ℝ))),
          binomPMF j (μ ⟨0, by omega⟩ : ℝ) s / binomCDF (j + 1) y (s : ℝ) := by
      intro j hj; have hjT : j < T := Finset.mem_range.mp hj; simp only [dif_pos hjT]
      have hpart : (Set.univ : Set (tsSpace N T T)) =
          ⋃ s ∈ Finset.range (j + 1), {ω | tsSuccFirst (by omega) (le_of_lt hjT) ω = s} := by
        ext ω; simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_range, Set.mem_setOf_eq, true_iff]
        refine ⟨tsSuccFirst (by omega) (le_of_lt hjT) ω, ?_, rfl⟩
        unfold tsSuccFirst
        exact (Finset.sum_le_sum fun m _ => show (if hm : m < j then (if ω.1 ⟨0, by omega⟩ ⟨m, by omega⟩ then 1 else 0) else 0) ≤ 1 by
          split_ifs <;> omega).trans_lt (by simp)
      have hdisj : ((Finset.range (j + 1)) : Set ℕ).PairwiseDisjoint
          (fun s => {ω : tsSpace N T T | tsSuccFirst (by omega) (le_of_lt hjT) ω = s}) :=
        fun s₁ _ s₂ _ hne => Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
      rw [← setIntegral_univ, hpart, integral_biUnion_finset _
        (fun s _ => measurable_tsSuccFirst (by omega) (le_of_lt hjT) (measurableSet_singleton s)) hdisj
        (fun _ _ => (Integrable.of_bound
          ((measurable_from_top (f := fun s : ℕ =>
            if s ≤ Nat.floor (y * (j : ℝ)) then 1 / binomCDF (j + 1) y (s : ℝ) else 0)).comp
            (measurable_tsSuccFirst (by omega) (le_of_lt hjT))).aestronglyMeasurable
          (1 / (1 - y) ^ (j + 1)) (ae_of_all _ fun ω => by
            change ‖if tsSuccFirst (by omega) (le_of_lt hjT) ω ≤ Nat.floor (y * (j : ℝ))
              then 1 / binomCDF (j + 1) y (tsSuccFirst (by omega) (le_of_lt hjT) ω : ℝ) else 0‖ ≤ _
            split_ifs
            · rw [Real.norm_of_nonneg (div_nonneg zero_le_one (binomCDF_nonneg _ (le_of_lt hy0) (le_of_lt hy1) _))]
              have hlb : (1 - y) ^ (j + 1) ≤ binomCDF (j + 1) y (tsSuccFirst (by omega) (le_of_lt hjT) ω : ℝ) := by
                unfold binomCDF
                have := Finset.single_le_sum (fun k _ => binomPMF_nonneg (j + 1) (le_of_lt hy0) (le_of_lt hy1) k)
                  (by simp [Nat.cast_nonneg] : (0 : ℕ) ∈ (Finset.range (j + 2)).filter
                    (fun k : ℕ => (k : ℝ) ≤ (tsSuccFirst (by omega) (le_of_lt hjT) ω : ℝ)))
                simpa [binomPMF] using this
              exact div_le_div_of_nonneg_left zero_le_one (pow_pos (sub_pos.mpr hy1) _) hlb
            · simp; positivity)).integrableOn)]
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [setIntegral_congr_fun
            (s := {ω : tsSpace N T T | tsSuccFirst (by omega) (le_of_lt hjT) ω = s})
            (g := fun _ => if s ≤ Nat.floor (y * (j : ℝ)) then 1 / binomCDF (j + 1) y (s : ℝ) else 0)
            (measurable_tsSuccFirst (by omega) (le_of_lt hjT) (measurableSet_singleton s))
            (fun ω hω => by simp only [Set.mem_setOf_eq] at hω; simp only [hω]),
          setIntegral_const, smul_eq_mul, tsSuccFirst_prob_eq (by omega) μ j s (le_of_lt hjT) (le_of_lt hjT)]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm_j]
    by_cases hμlt : (μ ⟨0, by omega⟩ : ℝ) < 1
    · set D := bernoulliKL y (μ ⟨0, by omega⟩ : ℝ)
      have hDpos : 0 < D := bernoulliKL_pos hy0 hyμ hμlt
      have hDpin : 2 * (Δy / 2) ^ 2 ≤ D := by
        have := bernoulliKL_ge_pinsker hy0 hyμ hμlt; rwa [hΔy'] at this
      calc _ ≤ ∑ j ∈ Finset.range T, ((μ ⟨0, by omega⟩ : ℝ) / (Δy / 2)) * Real.exp (-D * (j : ℝ)) :=
            Finset.sum_le_sum fun j _ => by have := smalls_ratio_sum_le hy0 hyμ hμlt j; rwa [hΔy'] at this
        _ = ((μ ⟨0, by omega⟩ : ℝ) / (Δy / 2)) * ∑ j ∈ Finset.range T, Real.exp (-D * (j : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / (Δy / 2)) * (2 / min D 1) :=
            mul_le_mul (div_le_div_of_nonneg_right (le_of_lt hμlt) (by positivity))
              (sum_exp_neg_le hDpos T) (Finset.sum_nonneg fun _ _ => le_of_lt (Real.exp_pos _)) (by positivity)
        _ ≤ (1 / (Δy / 2)) * (3 / (Δy / 2) ^ 2) := by
            have hdiv : 2 / min D 1 ≤ 3 / (Δy / 2) ^ 2 := by
              by_cases hD1 : D ≤ 1
              · rw [min_eq_left hD1]
                have h1 : 2 / D ≤ 1 / (Δy / 2) ^ 2 := by
                  rw [div_le_div_iff₀ hDpos (by positivity)]; linarith
                have hsum : 1 / (Δy / 2) ^ 2 + 2 / (Δy / 2) ^ 2 = 3 / (Δy / 2) ^ 2 := by ring
                linarith [show 0 < 2 / (Δy / 2) ^ 2 by positivity]
              · rw [min_eq_right (le_of_not_ge hD1), div_one]
                have : 2 ≤ 2 / (Δy / 2) ^ 2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
                have hsum : 2 / (Δy / 2) ^ 2 + 1 / (Δy / 2) ^ 2 = 3 / (Δy / 2) ^ 2 := by ring
                linarith [show 0 < 1 / (Δy / 2) ^ 2 by positivity]
            exact mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 24 / Δy ^ 3 := by ring
    · have hμeq : (μ ⟨0, by omega⟩ : ℝ) = 1 := le_antisymm hμ1 (not_lt.mp hμlt)
      have hterm0 : ∀ j ∈ Finset.range T,
          ∑ s ∈ (Finset.range (j + 1)).filter (fun s => s ≤ Nat.floor (y * (j : ℝ))),
            binomPMF j 1 s / binomCDF (j + 1) y (s : ℝ) =
          if j = 0 then 1 / (1 - y) else 0 := fun j _ => by
        cases j with
        | zero => simp [binomPMF, binomCDF]
        | succ j =>
          simp only [Nat.succ_ne_zero, if_false]
          refine Finset.sum_eq_zero fun s hs => ?_
          have hlt : s < j + 1 := by
            have h1 := (Nat.cast_le.mpr (Finset.mem_filter.mp hs).2).trans (Nat.floor_le (by positivity))
            have h2 : y * ((j + 1 : ℕ) : ℝ) < ((j + 1 : ℕ) : ℝ) := by nlinarith [show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) by positivity]
            exact_mod_cast (lt_of_le_of_lt h1 h2)
          rw [binomPMF_one_prob (j + 1) s (le_of_lt hlt), if_neg (ne_of_lt hlt), zero_div]
      rw [show (μ ⟨0, by omega⟩ : ℝ) = 1 from hμeq, Finset.sum_congr rfl hterm0, Finset.sum_ite_eq']
      have h1 : 1 / (1 - y) ≤ 2 / Δy := by
        calc 1 / (1 - y) ≤ 1 / (Δy / 2) := div_le_div_of_nonneg_left zero_le_one (by positivity) h1y
          _ = 2 / Δy := by ring
      have h2 : 2 / Δy ≤ 24 / Δy ^ 3 := by
        rw [div_le_div_iff₀ hΔy (by positivity)]
        nlinarith [show Δy ^ 2 ≤ 1 by nlinarith [hΔy, hΔy1]]
      split_ifs <;> linarith [show 0 < 24 / Δy ^ 3 by positivity]
  have havg_sum := sum_avgGeomTruncExp_all_le hT hy0 hyμ hμ1
  dsimp only at havg_sum
  rw [hΔy'] at havg_sum
  have hsimp : (4 * Real.log (T : ℝ) / (Δy / 2) ^ 2 + 1) * (1 + 2 / (Δy / 2)) + 3 / (Δy / 2) ^ 3 + 16 =
      (16 * Real.log (T : ℝ) / Δy ^ 2 + 1) * (1 + 4 / Δy) + 24 / Δy ^ 3 + 16 := by ring
  rw [hsimp] at havg_sum
  have hBmul : B * ((∫ ω, smallSum ω ∂P) + 4 / Δy) ≤ B * (24 / Δy ^ 3 + 4 / Δy) :=
    mul_le_mul_of_nonneg_left (by linarith [hsmall_exp]) hBnn
  linarith [hsum_all, hBmul, havg_sum]

-- === MODULE: M12_Part.lean ===
/-- Proof of Theorem 2 (`N`-armed stochastic bandit regret bound). -/
theorem prove_claim_2 : claim_2 := by
  intro N hN ν hprob hsupp hgap
  refine ⟨3000, by norm_num, 3, fun T hT => ?_⟩
  rw [genRegretExp_eq_tsRegretExp (by omega) ν hprob hsupp T]
  let μ : Fin N → unitInterval := fun i => clampUnit (armMean (ν i))
  have hμ_eq : ∀ i : Fin N, (μ i : ℝ) = armMean (ν i) := fun i =>
    clampUnit_coe_eq_of_mem (armMean_mem_Icc (hsupp i))
  have hgapμ : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ) := fun i hi => by
    rw [hμ_eq, hμ_eq]; exact hgap i hi
  set sub := Finset.univ.erase (⟨0, by omega⟩ : Fin N)
  set S := ∑ a ∈ sub, 1 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ^ 2
  have hS_eq : S = ∑ a ∈ sub, 1 / (armMean (ν ⟨0, by omega⟩) - armMean (ν a)) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [hμ_eq, hμ_eq]
  rw [← hS_eq]
  have hlog1 : (1 : ℝ) ≤ Real.log (T : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos 1)
          (by linarith [show (3 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT])
  have hN_le_S : ((N : ℝ) - 1) ≤ S := by
    have : ((N : ℝ) - 1) = ∑ _a ∈ sub, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [this]; refine Finset.sum_le_sum fun a ha => ?_
    have hΔpos : 0 < (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) := sub_pos.mpr (hgapμ a (Finset.mem_erase.mp ha).1)
    have hΔ1 : (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) ≤ 1 := by linarith [(μ ⟨0, by omega⟩).2.2, (μ a).2.1]
    exact (one_le_div (by positivity)).mpr (by nlinarith)
  have h1_le_S : 1 ≤ S := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hinv1_le_S : ∑ a ∈ sub, 1 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ≤ S :=
    Finset.sum_le_sum fun a ha => by
      have hΔpos : 0 < (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) := sub_pos.mpr (hgapμ a (Finset.mem_erase.mp ha).1)
      have hΔ1 : (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) ≤ 1 := by linarith [(μ ⟨0, by omega⟩).2.2, (μ a).2.1]
      exact (div_le_div_iff₀ hΔpos (by positivity)).mpr (by nlinarith)
  let P := tsMeasure N T T μ
  have hE_meas : ∀ t : Fin T, MeasurableSet (tsEventE (by omega) le_rfl μ t)ᶜ := fun t => by
    rw [show tsEventE (by omega) le_rfl μ t = ⋂ i : Fin N, {ω : tsSpace N T T |
      tsInSaturated (by omega) le_rfl μ ω t.val i →
      (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t ∧
      tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2} by
      ext ω; simp [tsEventE]]
    refine (MeasurableSet.iInter fun i => ?_).compl
    have h1 : MeasurableSet {ω : tsSpace N T T | tsInSaturated (by omega) le_rfl μ ω t.val i} := by
      unfold tsInSaturated; by_cases hi : i = ⟨0, by omega⟩
      · simp [hi]
      · simp only [hi, ne_eq, not_false_eq_true, true_and]
        exact measurableSet_le measurable_const ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (by omega) le_rfl i t.val))
    rw [show {ω : tsSpace N T T |
        tsInSaturated (by omega) le_rfl μ ω t.val i →
        (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t ∧
        tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2} =
      {ω : tsSpace N T T | tsInSaturated (by omega) le_rfl μ ω t.val i}ᶜ ∪
      ({ω | (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t} ∩
       {ω | tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2})
      by ext ω; simp [imp_iff_not_or]]
    exact h1.compl.union ((measurableSet_le measurable_const (measurable_tsThetaAt (by omega) le_rfl i t)).inter
      (measurableSet_le (measurable_tsThetaAt (by omega) le_rfl i t) measurable_const))
  classical
  have hint_reg : Integrable (tsRegret (by omega) μ) P :=
    Integrable.of_bound (Finset.measurable_sum _ fun t _ =>
      measurable_const.sub ((measurable_from_top (f := fun a : Fin N => (μ a : ℝ))).comp (measurable_tsArmAt (by omega) le_rfl t))).aestronglyMeasurable
      (T : ℝ) (ae_of_all _ fun ω => by
        unfold tsRegret
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ => by
          by_cases h0 : tsArmAt (by omega) le_rfl ω t = ⟨0, by omega⟩
          · rw [h0, sub_self]
          · linarith [hgapμ _ h0])]
        exact (Finset.sum_le_sum (g := fun _ : Fin T => (1 : ℝ)) fun t _ => by linarith [(μ ⟨0, by omega⟩).2.2, (μ (tsArmAt (by omega) le_rfl ω t)).2.1]).trans_eq (by simp))
  have hint_E : Integrable (fun ω => ∑ t : Fin T, if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) P :=
    integrable_finsetSum _ fun t _ => Integrable.of_bound
      (Measurable.ite (hE_meas t) measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hint_Va : ∀ a ∈ sub, Integrable (fun ω =>
      ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
        (tsV (by omega) μ ω j ℓ a : ℝ)) P := fun a _ => by
    classical
    refine integrable_finsetSum _ fun j _ => ?_
    have hrew : ∀ ω, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (tsV (by omega) μ ω j ℓ a : ℝ) =
        ∑ ℓ ∈ Finset.range T, (tsV (by omega) μ ω j ℓ a : ℝ) := fun ω => by
      by_cases hlt : tsGamma (by omega) μ ω j < T
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hnot => ?_
        simp only [Finset.mem_range] at hnot
        have : tsV (by omega) μ ω j ℓ a = 0 := Finset.card_eq_zero.mpr
          (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hmc := ht.2.2.1
            have : tsMCountBefore (by omega) μ ω j t ≤ tsGamma (by omega) μ ω j :=
              Finset.card_le_card fun r hr => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
            omega)
        simp [this]
      · have hle : tsGamma (by omega) μ ω j ≤ T := (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
        rw [le_antisymm hle (not_lt.mp hlt), Finset.sum_range_succ]
        have : tsV (by omega) μ ω j T a = 0 := Finset.card_eq_zero.mpr
          (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
            have hmc := ht.2.2.1
            have hlt' : tsMCountBefore (by omega) μ ω j t < T := by
              unfold tsMCountBefore
              calc _ ≤ ((Finset.univ : Finset (Fin T)).erase t).card := Finset.card_le_card fun r hr => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr ⊢
                    exact ⟨fun h => by subst h; omega, trivial⟩
                _ = T - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
                _ < T := by omega
            omega)
        simp [this]
    simp_rw [hrew]
    refine integrable_finsetSum _ fun ℓ _ => Integrable.of_bound
      (f := fun ω : tsSpace N T T => (tsV (by omega) μ ω j ℓ a : ℝ))
      ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (by
      have heq : (fun ω : tsSpace N T T => tsV (by omega) μ ω j ℓ a) = fun ω =>
          ∑ t : Fin T, if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
            tsMCountBefore (by omega) μ ω j t = ℓ ∧ tsIsBestSaturated (by omega) μ ω t a then 1 else 0 := by
        ext ω; unfold tsV; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
      rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite
        ((measurable_tsInInterval (by omega) j t).inter
          ((measurable_tsEventM (by omega) μ t).compl.inter
            ((measurable_tsMCountBefore (by omega) μ j t (measurableSet_singleton ℓ)).inter
              (measurable_tsIsBestSaturated (by omega) μ t a))))
        measurable_const measurable_const)).aestronglyMeasurable
      (T : ℝ) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
  set Cunsat := ∑ u ∈ sub, (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) *
      ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)))
  have hV_int : Integrable (fun ω => ∑ a ∈ sub, (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ))) *
      ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (tsV (by omega) μ ω j ℓ a : ℝ)) P :=
    integrable_finsetSum sub fun a ha => (hint_Va a ha).const_mul (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)))
  have hCV_int : Integrable (fun ω => Cunsat + ∑ a ∈ sub, (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ))) *
      ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (tsV (by omega) μ ω j ℓ a : ℝ)) P :=
    (integrable_const Cunsat).add hV_int
  have hdec := integral_mono hint_reg (hCV_int.add (hint_E.const_mul 2))
    (fun ω => by
      have h := n_arm_regret_decomp hN (by omega : 1 ≤ T) μ hgapμ ω
      have hswap : (∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
            ∑ a ∈ sub, (tsV (by omega) μ ω j ℓ a : ℝ) * (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)))) =
          ∑ a ∈ sub, (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ))) *
            ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (tsV (by omega) μ ω j ℓ a : ℝ) := by
        trans ∑ j ∈ Finset.range T, ∑ a ∈ sub, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1),
            (tsV (by omega) μ ω j ℓ a : ℝ) * (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)))
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [Pi.add_apply]
      rw [← hswap]
      refine h.trans_eq ?_
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr (by ext u; simp [sub]) fun _ _ => rfl) ?_) ?_
      · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ =>
          Finset.sum_congr (by ext a; simp [sub]) fun a _ => rfl
      · exact congrArg (2 * ·) (Finset.sum_congr rfl fun t _ => by
          by_cases ht : ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ <;> simp [ht]))
  simp only [Pi.add_apply] at hdec
  rw [integral_add hCV_int (hint_E.const_mul 2),
      integral_add (integrable_const Cunsat) hV_int,
      integral_const, integral_finsetSum sub fun a ha => (hint_Va a ha).const_mul _,
      integral_const_mul] at hdec
  simp only [probReal_univ, smul_eq_mul, one_mul] at hdec
  -- Bound B
  set B := (∑ u ∈ sub, (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ)) + 4 * ((N : ℝ) - 1)
  have hB_le : B ≤ 29 * S * Real.log (T : ℝ) := by
    have h1 : ∑ u ∈ sub, (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ) ≤
        24 * Real.log (T : ℝ) * S + ((N : ℝ) - 1) := by
      calc _ ≤ ∑ u ∈ sub, (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + 1) :=
            Finset.sum_le_sum fun u hu => le_of_lt (Nat.ceil_lt_add_one (by
              unfold tsThreshold; have := sub_pos.mpr (hgapμ u (Finset.mem_erase.mp hu).1); positivity))
        _ = 24 * Real.log (T : ℝ) * S + ((N : ℝ) - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            congr 1; unfold tsThreshold; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
    nlinarith
  -- Bound unsaturated term
  have hunsat_le : (∑ u ∈ sub, (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) *
        ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)))) ≤
      25 * S * Real.log (T : ℝ) := by
    calc _ ≤ ∑ u ∈ sub, (24 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + 1) :=
          Finset.sum_le_sum fun u hu => by
            have hΔu : 0 < (μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ) := sub_pos.mpr (hgapμ u (Finset.mem_erase.mp hu).1)
            have hΔ1 : (μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ) ≤ 1 := by linarith [(μ ⟨0, by omega⟩).2.2, (μ u).2.1]
            unfold tsThreshold; have : 24 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) ^ 2 *
              ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) = 24 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) := by field_simp
            linarith
      _ = 24 * Real.log (T : ℝ) * (∑ u ∈ sub, 1 / ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) + ((N : ℝ) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 25 * S * Real.log (T : ℝ) := by nlinarith
  -- Bound E(t) error term
  have hE_le : 2 * (∫ ω, ∑ t : Fin T, (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) ∂P) ≤
      8 * ((N : ℝ) - 1) := by
    rw [integral_finsetSum (f := fun t ω => if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) _ fun t _ => Integrable.of_bound
      (Measurable.ite (hE_meas t) measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by split_ifs <;> norm_num)]
    have h1 : ∀ t : Fin T, (∫ ω, (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) ∂P) ≤
        4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2 := fun t => by
      have heq : (fun ω : tsSpace N T T => if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) =
          ((tsEventE (by omega) le_rfl μ t)ᶜ).indicator (fun _ => (1 : ℝ)) := by ext ω; simp [Set.indicator]
      rw [heq, integral_indicator (hE_meas t), setIntegral_const, smul_eq_mul, mul_one]
      have hc := probReal_compl_eq_one_sub (μ := P) (hE_meas t).of_compl
      have h4 := (aux_proof_6 N T hN (by omega) μ hgapμ).1 t
      linarith
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
    calc _ ≤ 2 * ∑ _t : Fin T, (4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h1 t) (by norm_num)
      _ = 8 * ((N : ℝ) - 1) / (T : ℝ) := by simp; field_simp; ring
      _ ≤ 8 * ((N : ℝ) - 1) := by
          have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          exact div_le_self (by linarith) (by exact_mod_cast (show 1 ≤ T by omega))
  -- Bound each arm a's saturated contribution via n_arm_cnt_exp_le!
  have hsat_a : ∀ a ∈ sub,
      (∫ ω, (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ))) *
        ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (tsV (by omega) μ ω j ℓ a : ℝ) ∂P) ≤
      B * (72 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ^ 2 + 12) +
      (48 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) +
       264 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ^ 2 + 63) := by
    intro a ha
    have ha0 : a ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp ha).1
    set Δa := (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)
    have hΔa : 0 < Δa := sub_pos.mpr (hgapμ a ha0)
    have hΔa1 : Δa ≤ 1 := by linarith [(μ ⟨0, by omega⟩).2.2, (μ a).2.1]
    set ya := (μ a : ℝ) + Δa / 2
    have hcnt := n_arm_cnt_exp_le hN (by omega : 1 ≤ T) μ hgapμ ya
      (by dsimp [ya]; linarith [(μ a).2.1]) (by dsimp [ya, Δa]; linarith)
      (by dsimp [ya, Δa]; linarith)
      (fun t ω => tsIsBestSaturated (by omega) μ ω t a)
      (fun t => measurable_tsIsBestSaturated (by omega) μ t a)
      (fun t ω ω' hz hu => by
        have hs := tsStateAt_congr_beta (by omega) le_rfl hz t.val (fun r hr => hu r (by omega))
        unfold tsIsBestSaturated tsInSaturated tsPlaysAt tsSuccAt tsFailAt; simp only [hs])
      (fun t ω hbest i hi => by
        have hcmp := hbest.2 i hi
        have hμle : (μ i : ℝ) ≤ (μ a : ℝ) := by rcases hcmp with h | ⟨h, _⟩ <;> linarith
        dsimp [ya, Δa]; linarith)
      (fun j ℓ t₁ t₂ t₃ ω h12 h23 h1 h3 =>
        (tsInV_contiguous (by omega) μ ω j ℓ a h12 h23 h1 h3).2.2.2)
    have hΔy : 2 * ((μ ⟨0, by omega⟩ : ℝ) - ya) = Δa := by dsimp [ya, Δa]; ring
    rw [hΔy] at hcnt
    rw [integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hcnt (by positivity : 0 ≤ 3 * Δa)
    have halg : 3 * Δa * (B * (24 / Δa ^ 3 + 4 / Δa) +
          ((16 * Real.log (T : ℝ) / Δa ^ 2 + 1) * (1 + 4 / Δa) + 24 / Δa ^ 3 + 16)) =
        B * (72 / Δa ^ 2 + 12) +
        (48 * Real.log (T : ℝ) / Δa + 192 * Real.log (T : ℝ) / Δa ^ 2 +
         72 / Δa ^ 2 + 12 + 51 * Δa) := by field_simp; ring
    rw [halg] at hmul
    refine hmul.trans ?_
    have h72 : 72 / Δa ^ 2 ≤ 72 * Real.log (T : ℝ) / Δa ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsum192 : (192 : ℝ) * Real.log (T : ℝ) / Δa ^ 2 + 72 * Real.log (T : ℝ) / Δa ^ 2 =
        264 * Real.log (T : ℝ) / Δa ^ 2 := by ring
    linarith [h72, hsum192, show 51 * Δa ≤ 51 by linarith]
  have hsat_tot : (∑ a ∈ sub, ∫ ω, (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ))) *
        ∑ j ∈ Finset.range T, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (tsV (by omega) μ ω j ℓ a : ℝ) ∂P) ≤
      B * (84 * S) + 375 * S * Real.log (T : ℝ) := by
    calc _ ≤ ∑ a ∈ sub, (B * (72 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ^ 2 + 12) +
              (48 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) +
               264 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ^ 2 + 63)) :=
          Finset.sum_le_sum hsat_a
      _ = B * (72 * S + 12 * ((N : ℝ) - 1)) +
          (48 * Real.log (T : ℝ) * (∑ a ∈ sub, 1 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ))) +
           264 * Real.log (T : ℝ) * S + 63 * ((N : ℝ) - 1)) := by
          have hcard_sub : (sub.card : ℝ) = (N : ℝ) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          have h1 : ∑ a ∈ sub, 72 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ^ 2 = 72 * S := by
            dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          have h2 : ∑ a ∈ sub, 48 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) =
              48 * Real.log (T : ℝ) * ∑ a ∈ sub, 1 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          have h3 : ∑ a ∈ sub, 264 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ^ 2 =
              264 * Real.log (T : ℝ) * S := by
            dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, h1,
              Finset.sum_const, nsmul_eq_mul, hcard_sub,
              Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h3,
              Finset.sum_const, nsmul_eq_mul, hcard_sub]; ring
      _ ≤ B * (84 * S) + 375 * S * Real.log (T : ℝ) := by
          have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hBnn : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by linarith)
          nlinarith
  show ∫ ω, tsRegret (by omega) μ ω ∂P ≤ 3000 * (S ^ 2 * Real.log (T : ℝ))
  have hSnn : 0 ≤ S := by linarith
  have hS_le_sq : S ≤ S ^ 2 := by nlinarith
  have hBS : B * (84 * S) ≤ 2436 * (S ^ 2 * Real.log (T : ℝ)) := by nlinarith
  have hSlog_le : S * Real.log (T : ℝ) ≤ S ^ 2 * Real.log (T : ℝ) :=
    mul_le_mul_of_nonneg_right hS_le_sq (by linarith)
  have hE_S : 8 * ((N : ℝ) - 1) ≤ 8 * (S ^ 2 * Real.log (T : ℝ)) := by nlinarith
  dsimp only [Cunsat] at hdec
  linarith [hdec, hunsat_le, hsat_tot, hBS, hSlog_le, hE_S,
    show (0 : ℝ) ≤ S ^ 2 * Real.log (T : ℝ) by positivity]

/-- Proof of Remark 1 (alternate `N`-armed stochastic bandit regret bound). -/
theorem prove_claim_4 : claim_4 := by
  intro N hN ν hprob hsupp hgap
  refine ⟨3000, by norm_num, 3, fun T hT => ?_⟩
  dsimp only
  set gaps := (Finset.univ.erase (⟨0, by omega⟩ : Fin N)).image
    (fun a => armMean (ν ⟨0, by omega⟩) - armMean (ν a))
  have hne : gaps.Nonempty := Finset.Nonempty.image ⟨⟨1, by omega⟩, by simp [Fin.ext_iff]⟩ _
  rw [genRegretExp_eq_tsRegretExp (by omega) ν hprob hsupp T]
  let μ : Fin N → unitInterval := fun i => clampUnit (armMean (ν i))
  have hμ_eq : ∀ i : Fin N, (μ i : ℝ) = armMean (ν i) := fun i =>
    clampUnit_coe_eq_of_mem (armMean_mem_Icc (hsupp i))
  have hgapμ : ∀ i : Fin N, i ≠ ⟨0, by omega⟩ → (μ i : ℝ) < (μ ⟨0, by omega⟩ : ℝ) := fun i hi => by
    rw [hμ_eq, hμ_eq]; exact hgap i hi
  set sub := Finset.univ.erase (⟨0, by omega⟩ : Fin N)
  set Δmin := gaps.min' hne
  set Δmax := gaps.max' hne
  set S := ∑ a ∈ sub, 1 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ^ 2
  have hS_eq : S = ∑ a ∈ sub, 1 / (armMean (ν ⟨0, by omega⟩) - armMean (ν a)) ^ 2 :=
    Finset.sum_congr rfl fun a _ => by rw [hμ_eq, hμ_eq]
  rw [← hS_eq]
  have hmin_mem := Finset.min'_mem gaps hne
  have hmax_mem := Finset.max'_mem gaps hne
  rcases Finset.mem_image.mp hmin_mem with ⟨a_min, ha_min, hΔmin_eq⟩
  rcases Finset.mem_image.mp hmax_mem with ⟨a_max, ha_max, hΔmax_eq⟩
  have hΔmin_pos : 0 < Δmin := by
    dsimp only [Δmin]; rw [← hΔmin_eq]; exact sub_pos.mpr (hgap a_min (Finset.mem_erase.mp ha_min).1)
  have hΔmin_le_max : Δmin ≤ Δmax := Finset.min'_le gaps Δmax hmax_mem
  have hΔmax_le1 : Δmax ≤ 1 := by
    dsimp only [Δmax]; rw [← hΔmax_eq]; linarith [(armMean_mem_Icc (hsupp ⟨0, by omega⟩)).2, (armMean_mem_Icc (hsupp a_max)).1]
  have hΔmin_le1 : Δmin ≤ 1 := hΔmin_le_max.trans hΔmax_le1
  have hΔ_bounds : ∀ a ∈ sub,
      Δmin ≤ (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) ∧ (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) ≤ Δmax := fun a ha => by
    have hm : (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) ∈ gaps := by
      rw [hμ_eq, hμ_eq]; exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
    exact ⟨Finset.min'_le gaps _ hm, Finset.le_max' gaps _ hm⟩
  have hlog1 : (1 : ℝ) ≤ Real.log (T : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos 1)
          (by linarith [show (3 : ℝ) ≤ (T : ℝ) by exact_mod_cast hT])
  have hN_le_S : ((N : ℝ) - 1) ≤ S := by
    have : ((N : ℝ) - 1) = ∑ _a ∈ sub, (1 : ℝ) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    rw [this]; refine Finset.sum_le_sum fun a ha => ?_
    have hΔpos : 0 < (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) := sub_pos.mpr (hgapμ a (Finset.mem_erase.mp ha).1)
    have hΔ1 : (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) ≤ 1 := (hΔ_bounds a ha).2.trans hΔmax_le1
    exact (one_le_div (by positivity)).mpr (by nlinarith)
  have h1_le_S : 1 ≤ S := by
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hratio_ge1 : 1 ≤ Δmax / Δmin ^ 3 := by
    rw [one_le_div (by positivity)]; nlinarith [sq_nonneg Δmin]
  have hinv1_le_S : ∑ a ∈ sub, 1 / ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ)) ≤ S :=
    Finset.sum_le_sum fun a ha => by
      have hΔpos : 0 < (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) := sub_pos.mpr (hgapμ a (Finset.mem_erase.mp ha).1)
      have hΔ1 : (μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ) ≤ 1 := (hΔ_bounds a ha).2.trans hΔmax_le1
      exact (div_le_div_iff₀ hΔpos (by positivity)).mpr (by nlinarith)
  -- Apply n_arm_cnt_exp_le with pred := True and y := μ 0 - Δmin / 2!
  let P := tsMeasure N T T μ
  set yM := (μ ⟨0, by omega⟩ : ℝ) - Δmin / 2
  have hyM0 : 0 < yM := by
    have hge : (μ a_min : ℝ) ≤ yM := by
      dsimp only [yM, Δmin]; rw [← hΔmin_eq, hμ_eq ⟨0, by omega⟩, hμ_eq a_min]; linarith
    have hgt : (μ a_min : ℝ) < yM := by
      dsimp only [yM, Δmin]; rw [← hΔmin_eq, hμ_eq ⟨0, by omega⟩, hμ_eq a_min]; linarith
    have : 0 ≤ (μ a_min : ℝ) := (μ a_min).2.1
    linarith
  have hyMμ : yM < (μ ⟨0, by omega⟩ : ℝ) := by dsimp [yM]; linarith
  have hcnt := n_arm_cnt_exp_le hN (by omega : 1 ≤ T) μ hgapμ yM hyM0 hyMμ
    (by dsimp [yM]; linarith)
    (fun _ _ => True) (fun _ => MeasurableSet.univ) (fun _ _ _ _ _ => Iff.rfl)
    (fun _ _ _ i hi => by
      have hle := (hΔ_bounds i (Finset.mem_erase.mpr ⟨hi.1, Finset.mem_univ _⟩)).1
      dsimp [yM]; linarith)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)
  have hΔy : 2 * ((μ ⟨0, by omega⟩ : ℝ) - yM) = Δmin := by dsimp [yM]; ring
  rw [hΔy] at hcnt
  -- Compare ∑_{a} V_j^{ℓ,a} * (3 Δa) <= 3 Δmax * |I_j(ℓ)|
  have hV_le_I : ∀ ω j ℓ,
      letI := Classical.propDecidable
      ∑ a ∈ sub, (tsV (by omega) μ ω j ℓ a : ℝ) * (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ))) ≤
      3 * Δmax * ((((Finset.univ : Finset (Fin T)).filter (fun t =>
        tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
        tsMCountBefore (by omega) μ ω j t = ℓ ∧ True)).card : ℝ)) := by
    intro ω j ℓ; classical
    have h1 : ∑ a ∈ sub, (tsV (by omega) μ ω j ℓ a : ℝ) * (3 * ((μ ⟨0, by omega⟩ : ℝ) - (μ a : ℝ))) ≤
        3 * Δmax * ∑ a ∈ sub, (tsV (by omega) μ ω j ℓ a : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun a ha => ?_
      have h := (hΔ_bounds a ha).2; nlinarith [Nat.cast_nonneg (α := ℝ) (tsV (by omega) μ ω j ℓ a)]
    have hcard_le : ∑ a ∈ sub, tsV (by omega) μ ω j ℓ a ≤
        ((Finset.univ : Finset (Fin T)).filter (fun t =>
          tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
          tsMCountBefore (by omega) μ ω j t = ℓ ∧ True)).card := by
      unfold tsV
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card fun t ht => ?_
        rcases Finset.mem_biUnion.mp ht with ⟨a, _, ha⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
        exact ⟨ha.1, ha.2.1, ha.2.2.1, trivial⟩
      · intro a₁ _ a₂ _ hne; refine Finset.disjoint_left.mpr fun t h1 h2 => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hb1 := h1.2.2.2
        have hb2 := h2.2.2.2
        have c1 := hb1.2 a₂ hb2.1; have c2 := hb2.2 a₁ hb1.1
        rcases c1 with l1 | ⟨e1, le1⟩ <;> rcases c2 with l2 | ⟨e2, le2⟩
        · linarith
        · linarith
        · linarith
        · exact hne (Fin.ext (le_antisymm le1 le2))
    have h3Δ : 0 ≤ 3 * Δmax := by linarith [hΔmin_pos, hΔmin_le_max]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ h3Δ)
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr (hcard_le.trans_eq (by congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]))
  -- Combine with n_arm_regret_decomp and aux_proof_6!
  let Icnt : ℕ → ℕ → tsSpace N T T → ℕ := fun j ℓ ω =>
    letI := Classical.propDecidable
    ((Finset.univ : Finset (Fin T)).filter (fun t =>
      tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
      tsMCountBefore (by omega) μ ω j t = ℓ ∧ True)).card
  have hE_meas : ∀ t : Fin T, MeasurableSet (tsEventE (by omega) le_rfl μ t)ᶜ := fun t => by
    rw [show tsEventE (by omega) le_rfl μ t = ⋂ i : Fin N, {ω : tsSpace N T T |
      tsInSaturated (by omega) le_rfl μ ω t.val i →
      (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t ∧
      tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2} by
      ext ω; simp [tsEventE]]
    refine (MeasurableSet.iInter fun i => ?_).compl
    have h1 : MeasurableSet {ω : tsSpace N T T | tsInSaturated (by omega) le_rfl μ ω t.val i} := by
      unfold tsInSaturated; by_cases hi : i = ⟨0, by omega⟩
      · simp [hi]
      · simp only [hi, ne_eq, not_false_eq_true, true_and]
        exact measurableSet_le measurable_const ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (measurable_tsPlaysAt (by omega) le_rfl i t.val))
    rw [show {ω : tsSpace N T T |
        tsInSaturated (by omega) le_rfl μ ω t.val i →
        (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t ∧
        tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2} =
      {ω : tsSpace N T T | tsInSaturated (by omega) le_rfl μ ω t.val i}ᶜ ∪
      ({ω | (μ i : ℝ) - ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2 ≤ tsThetaAt (by omega) le_rfl ω i t} ∩
       {ω | tsThetaAt (by omega) le_rfl ω i t ≤ (μ i : ℝ) + ((μ ⟨0, by omega⟩ : ℝ) - (μ i : ℝ)) / 2})
      by ext ω; simp [imp_iff_not_or]]
    exact h1.compl.union ((measurableSet_le measurable_const (measurable_tsThetaAt (by omega) le_rfl i t)).inter
      (measurableSet_le (measurable_tsThetaAt (by omega) le_rfl i t) measurable_const))
  classical
  have hint_reg : Integrable (tsRegret (by omega) μ) P :=
    Integrable.of_bound (Finset.measurable_sum _ fun t _ =>
      measurable_const.sub ((measurable_from_top (f := fun a : Fin N => (μ a : ℝ))).comp (measurable_tsArmAt (by omega) le_rfl t))).aestronglyMeasurable
      (T : ℝ) (ae_of_all _ fun ω => by
        unfold tsRegret
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun t _ => by
          by_cases h0 : tsArmAt (by omega) le_rfl ω t = ⟨0, by omega⟩
          · rw [h0, sub_self]
          · linarith [hgapμ _ h0])]
        exact (Finset.sum_le_sum (g := fun _ : Fin T => (1 : ℝ)) fun t _ => by
          linarith [(μ ⟨0, by omega⟩).2.2, (μ (tsArmAt (by omega) le_rfl ω t)).2.1]).trans_eq (by simp))
  have hint_E : Integrable (fun ω => ∑ t : Fin T, if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) P :=
    integrable_finsetSum _ fun t _ => Integrable.of_bound
      (Measurable.ite (hE_meas t) measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by split_ifs <;> simp)
  have hint_I : Integrable (fun ω => ∑ j ∈ Finset.range T,
      ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (Icnt j ℓ ω : ℝ)) P := by
    classical
    refine integrable_finsetSum _ fun j _ => ?_
    have hrew : ∀ ω, ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (Icnt j ℓ ω : ℝ) =
        ∑ ℓ ∈ Finset.range T, (Icnt j ℓ ω : ℝ) := fun ω => by
      by_cases hlt : tsGamma (by omega) μ ω j < T
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hnot => ?_
        simp only [Finset.mem_range] at hnot
        have : Icnt j ℓ ω = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
          have ⟨_, _, hmc, _⟩ := (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact ht :
            tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
            tsMCountBefore (by omega) μ ω j t = ℓ ∧ True)
          have : tsMCountBefore (by omega) μ ω j t ≤ tsGamma (by omega) μ ω j :=
            Finset.card_le_card fun r hr => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
          omega)
        simp [this]
      · have hle : tsGamma (by omega) μ ω j ≤ T := (Finset.card_le_univ _).trans_eq (Fintype.card_fin T)
        rw [le_antisymm hle (not_lt.mp hlt), Finset.sum_range_succ]
        have : Icnt j T ω = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
          have ⟨_, _, hmc, _⟩ := (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht; exact ht :
            tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
            tsMCountBefore (by omega) μ ω j t = T ∧ True)
          have hlt' : tsMCountBefore (by omega) μ ω j t < T := by
            unfold tsMCountBefore
            calc _ ≤ ((Finset.univ : Finset (Fin T)).erase t).card := Finset.card_le_card fun r hr => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr ⊢
                  exact ⟨fun h => by subst h; omega, trivial⟩
              _ = T - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
              _ < T := by omega
          omega)
        simp [this]
    simp_rw [hrew]
    refine integrable_finsetSum _ fun ℓ _ => Integrable.of_bound
      ((measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (by
      have heq : Icnt j ℓ = fun ω => ∑ t : Fin T,
          if tsInInterval (by omega) ω j t ∧ ¬ tsEventM (by omega) μ ω t ∧
             tsMCountBefore (by omega) μ ω j t = ℓ ∧ True then 1 else 0 := by
        ext ω; dsimp only [Icnt]; rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ => by split_ifs <;> tauto
      rw [heq]; refine Finset.measurable_sum _ fun t _ => Measurable.ite
        ((measurable_tsInInterval (by omega) j t).inter
          ((measurable_tsEventM (by omega) μ t).compl.inter
            ((measurable_tsMCountBefore (by omega) μ j t (measurableSet_singleton ℓ)).inter MeasurableSet.univ)))
        measurable_const measurable_const)).aestronglyMeasurable
      (T : ℝ) (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin T))
  set B := (∑ u ∈ sub, (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ)) + 4 * ((N : ℝ) - 1)
  set Cunsat := ∑ u ∈ sub, (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) *
      ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)))
  have hCI_int : Integrable (fun ω => Cunsat + (3 * Δmax) * ∑ j ∈ Finset.range T,
      ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (Icnt j ℓ ω : ℝ)) P :=
    (integrable_const Cunsat).add (hint_I.const_mul (3 * Δmax))
  have hdec := integral_mono hint_reg (hCI_int.add (hint_E.const_mul 2))
    (fun ω => by
      have h := n_arm_regret_decomp hN (by omega : 1 ≤ T) μ hgapμ ω
      simp only [Pi.add_apply]
      refine h.trans ?_
      refine add_le_add (add_le_add (le_of_eq (Finset.sum_congr (by ext u; simp [sub]) fun _ _ => rfl)) ?_) (le_of_eq ?_)
      · refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun ℓ _ =>
          (Finset.sum_congr (by ext a; simp [sub]) fun _ _ => rfl).trans_le (hV_le_I ω j ℓ)).trans_eq ?_
        simp only [← Finset.mul_sum]
        refine congrArg ((3 * Δmax) * ·) (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ℓ _ => ?_)
        dsimp only [Icnt]
      · exact congrArg (2 * ·) (Finset.sum_congr rfl fun t _ => by
          by_cases ht : ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ <;> simp [ht]))
  simp only [Pi.add_apply] at hdec
  rw [integral_add hCI_int (hint_E.const_mul 2),
      integral_add (integrable_const Cunsat) (hint_I.const_mul (3 * Δmax)),
      integral_const, integral_const_mul, integral_const_mul] at hdec
  simp only [probReal_univ, smul_eq_mul, one_mul] at hdec
  have hB_le : B ≤ 29 * S * Real.log (T : ℝ) := by
    have h1 : ∑ u ∈ sub, (Nat.ceil (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) : ℝ) ≤
        24 * Real.log (T : ℝ) * S + ((N : ℝ) - 1) := by
      calc _ ≤ ∑ u ∈ sub, (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + 1) :=
            Finset.sum_le_sum fun u hu => le_of_lt (Nat.ceil_lt_add_one (by
              unfold tsThreshold; have := sub_pos.mpr (hgapμ u (Finset.mem_erase.mp hu).1); positivity))
        _ = 24 * Real.log (T : ℝ) * S + ((N : ℝ) - 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
                Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            congr 1; unfold tsThreshold; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
    nlinarith
  have hunsat_le : (∑ u ∈ sub, (tsThreshold T ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) *
        ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)))) ≤
      25 * S * Real.log (T : ℝ) := by
    calc _ ≤ ∑ u ∈ sub, (24 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) + 1) :=
          Finset.sum_le_sum fun u hu => by
            have hΔu : 0 < (μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ) := sub_pos.mpr (hgapμ u (Finset.mem_erase.mp hu).1)
            have hΔ1 : (μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ) ≤ 1 := (hΔ_bounds u hu).2.trans hΔmax_le1
            unfold tsThreshold; have : 24 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) ^ 2 *
              ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) = 24 * Real.log (T : ℝ) / ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ)) := by field_simp
            linarith
      _ = 24 * Real.log (T : ℝ) * (∑ u ∈ sub, 1 / ((μ ⟨0, by omega⟩ : ℝ) - (μ u : ℝ))) + ((N : ℝ) - 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 25 * S * Real.log (T : ℝ) := by nlinarith
  have hE_le : 2 * (∫ ω, ∑ t : Fin T, (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) ∂P) ≤
      8 * ((N : ℝ) - 1) := by
    rw [integral_finsetSum (f := fun t ω => if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) _ fun t _ => Integrable.of_bound
      (Measurable.ite (hE_meas t) measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by split_ifs <;> norm_num)]
    have h1 : ∀ t : Fin T, (∫ ω, (if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) ∂P) ≤
        4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2 := fun t => by
      have heq : (fun ω : tsSpace N T T => if ω ∈ (tsEventE (by omega) le_rfl μ t)ᶜ then (1 : ℝ) else 0) =
          ((tsEventE (by omega) le_rfl μ t)ᶜ).indicator (fun _ => (1 : ℝ)) := by ext ω; simp [Set.indicator]
      rw [heq, integral_indicator (hE_meas t), setIntegral_const, smul_eq_mul, mul_one]
      have hc := probReal_compl_eq_one_sub (μ := P) (hE_meas t).of_compl
      have h4 := (aux_proof_6 N T hN (by omega) μ hgapμ).1 t
      linarith
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (show 1 ≤ T by omega)
    calc _ ≤ 2 * ∑ _t : Fin T, (4 * ((N : ℝ) - 1) / (T : ℝ) ^ 2) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => h1 t) (by norm_num)
      _ = 8 * ((N : ℝ) - 1) / (T : ℝ) := by simp; field_simp; ring
      _ ≤ 8 * ((N : ℝ) - 1) := by
          have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          exact div_le_self (by linarith) (by exact_mod_cast (show 1 ≤ T by omega))
  have hterm_sat : 3 * Δmax * (∫ ω, ∑ j ∈ Finset.range T,
        ∑ ℓ ∈ Finset.range (tsGamma (by omega) μ ω j + 1), (Icnt j ℓ ω : ℝ) ∂P) ≤
      2811 * (Δmax / Δmin ^ 3 * S * Real.log (T : ℝ)) := by
    have hΔmax_pos : 0 < Δmax := lt_of_lt_of_le hΔmin_pos hΔmin_le_max
    have hsq1 : Δmin ^ 2 ≤ 1 := by nlinarith [hΔmin_pos, hΔmin_le1]
    have h1 := mul_le_mul_of_nonneg_left hcnt (by positivity : 0 ≤ 3 * Δmax)
    have h1d : 1 / Δmin ≤ 1 / Δmin ^ 3 :=
      (div_le_div_iff₀ hΔmin_pos (by positivity)).mpr (by nlinarith [hΔmin_pos, hsq1])
    have h2d : 1 / Δmin ^ 2 ≤ 1 / Δmin ^ 3 :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith [hΔmin_pos, hΔmin_le1])
    have h0d : 1 ≤ 1 / Δmin ^ 3 :=
      (one_le_div (by positivity)).mpr (by nlinarith [hΔmin_pos, hΔmin_le1, hsq1])
    have hB_t : 24 / Δmin ^ 3 + 4 / Δmin ≤ 28 / Δmin ^ 3 := by
      have h4 : 4 / Δmin ≤ 4 / Δmin ^ 3 := by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h1d (by norm_num : (0 : ℝ) ≤ 4)
      linarith [show (24 : ℝ) / Δmin ^ 3 + 4 / Δmin ^ 3 = 28 / Δmin ^ 3 by ring]
    have h2_t : (16 * Real.log (T : ℝ) / Δmin ^ 2 + 1) * (1 + 4 / Δmin) + 24 / Δmin ^ 3 + 16 ≤
        125 * Real.log (T : ℝ) / Δmin ^ 3 := by
      have hexp : (16 * Real.log (T : ℝ) / Δmin ^ 2 + 1) * (1 + 4 / Δmin) + 24 / Δmin ^ 3 + 16 =
          16 * Real.log (T : ℝ) / Δmin ^ 2 + 64 * Real.log (T : ℝ) / Δmin ^ 3 +
          4 / Δmin + 24 / Δmin ^ 3 + 17 := by ring
      have ha : 16 * Real.log (T : ℝ) / Δmin ^ 2 ≤ 16 * Real.log (T : ℝ) / Δmin ^ 3 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h2d (by positivity : 0 ≤ 16 * Real.log (T : ℝ))
      have hb : 4 / Δmin ≤ 4 * Real.log (T : ℝ) / Δmin ^ 3 := by
        have h4a : 4 / Δmin ≤ 4 / Δmin ^ 3 := by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h1d (by norm_num : (0 : ℝ) ≤ 4)
        have h4b : 4 / Δmin ^ 3 ≤ 4 * Real.log (T : ℝ) / Δmin ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hc : 24 / Δmin ^ 3 ≤ 24 * Real.log (T : ℝ) / Δmin ^ 3 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hd : 17 ≤ 17 * Real.log (T : ℝ) / Δmin ^ 3 := by
        have h17a : 17 ≤ 17 / Δmin ^ 3 := by simpa only [one_mul, mul_one, div_eq_mul_inv] using mul_le_mul_of_nonneg_left h0d (by norm_num : (0 : ℝ) ≤ 17)
        have h17b : 17 / Δmin ^ 3 ≤ 17 * Real.log (T : ℝ) / Δmin ^ 3 := div_le_div_of_nonneg_right (by linarith) (by positivity)
        linarith
      have htot : (16 : ℝ) * Real.log (T : ℝ) / Δmin ^ 3 + 64 * Real.log (T : ℝ) / Δmin ^ 3 +
          4 * Real.log (T : ℝ) / Δmin ^ 3 + 24 * Real.log (T : ℝ) / Δmin ^ 3 +
          17 * Real.log (T : ℝ) / Δmin ^ 3 = 125 * Real.log (T : ℝ) / Δmin ^ 3 := by ring
      rw [hexp]; linarith
    have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hBnn : 0 ≤ B := add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by linarith)
    have hprod1 : B * (28 / Δmin ^ 3) ≤ 812 * (S * Real.log (T : ℝ) / Δmin ^ 3) := by
      calc B * (28 / Δmin ^ 3) ≤ (29 * S * Real.log (T : ℝ)) * (28 / Δmin ^ 3) :=
            mul_le_mul_of_nonneg_right hB_le (by positivity)
        _ = 812 * (S * Real.log (T : ℝ) / Δmin ^ 3) := by ring
    have hprod2 : 125 * Real.log (T : ℝ) / Δmin ^ 3 ≤ 125 * (S * Real.log (T : ℝ) / Δmin ^ 3) := by
      have : 125 * Real.log (T : ℝ) / Δmin ^ 3 = (125 * Real.log (T : ℝ) / Δmin ^ 3) * 1 := by ring
      calc 125 * Real.log (T : ℝ) / Δmin ^ 3
          = 1 * (125 * Real.log (T : ℝ) / Δmin ^ 3) := by ring
        _ ≤ S * (125 * Real.log (T : ℝ) / Δmin ^ 3) := mul_le_mul_of_nonneg_right h1_le_S (by positivity)
        _ = 125 * (S * Real.log (T : ℝ) / Δmin ^ 3) := by ring
    have hBB : B * (24 / Δmin ^ 3 + 4 / Δmin) ≤ B * (28 / Δmin ^ 3) :=
      mul_le_mul_of_nonneg_left hB_t hBnn
    have h3 : 3 * Δmax * (937 * (S * Real.log (T : ℝ) / Δmin ^ 3)) =
        2811 * (Δmax / Δmin ^ 3 * S * Real.log (T : ℝ)) := by ring
    have hinner : B * (24 / Δmin ^ 3 + 4 / Δmin) +
        ((16 * Real.log (T : ℝ) / Δmin ^ 2 + 1) * (1 + 4 / Δmin) + 24 / Δmin ^ 3 + 16) ≤
        937 * (S * Real.log (T : ℝ) / Δmin ^ 3) := by linarith
    exact h1.trans ((mul_le_mul_of_nonneg_left hinner (by positivity)).trans_eq h3)
  show ∫ ω, tsRegret (by omega) μ ω ∂P ≤ 3000 * (Δmax / Δmin ^ 3 * S * Real.log (T : ℝ))
  have hSlog_nn : 0 ≤ S * Real.log (T : ℝ) := mul_nonneg (by linarith) (by linarith)
  have hSlog_le : S * Real.log (T : ℝ) ≤ Δmax / Δmin ^ 3 * S * Real.log (T : ℝ) := by
    have := mul_le_mul_of_nonneg_right hratio_ge1 hSlog_nn; linarith
  have hE_le' : 8 * ((N : ℝ) - 1) ≤ 8 * (Δmax / Δmin ^ 3 * S * Real.log (T : ℝ)) := by
    have hNS : (N : ℝ) - 1 ≤ S * Real.log (T : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog1 (show 0 ≤ S by linarith); linarith
    linarith
  dsimp only [Cunsat] at hdec
  linarith [hdec, hunsat_le, hterm_sat, hE_le', hSlog_le]

end Audit.A9129
