import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9134

open MeasureTheory ProbabilityTheory Real Matrix
open scoped BigOperators ENNReal NNReal Matrix

-- Core Gaussian, quadratic form, and conditional sub-Gaussian helpers
-- (verbatim from Audit.A8192)

noncomputable def stdGaussVec (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d => gaussianReal 0 1)

instance instIsProbStdGaussVec (d : ℕ) : IsProbabilityMeasure (stdGaussVec d) := by
  unfold stdGaussVec
  infer_instance

noncomputable def symQuadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  dotProduct x (A.mulVec x)

noncomputable def symNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (symQuadForm A x)

def condSubGaussian {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (m : MeasurableSpace Ω) (X : Ω → ℝ) (R : ℝ) : Prop :=
  Integrable X P ∧
  P[X | m] =ᵐ[P] 0 ∧
  ∀ lam : ℝ,
    Integrable (fun ω => Real.exp (lam * X ω)) P ∧
    P[fun ω => Real.exp (lam * X ω) | m] ≤ᵐ[P] fun _ => Real.exp (lam ^ 2 * R ^ 2 / 2)

-- Algorithm parameters and definitions from Agrawal and Goyal (arXiv:1209.3352)
-- (verbatim from Audit.A8192)

noncomputable def tsProbP : ℝ :=
  1 / (4 * Real.exp 1 * Real.sqrt Real.pi)

noncomputable def tsEll (d : ℕ) (R δ : ℝ) (t : ℕ) : ℝ :=
  R * Real.sqrt ((d : ℝ) * Real.log ((t : ℝ) ^ 3 / δ)) + 1

noncomputable def tsV (d : ℕ) (R δ : ℝ) (t : ℕ) : ℝ :=
  R * Real.sqrt (9 * (d : ℝ) * Real.log ((t : ℝ) / δ))

noncomputable def tsG (d N : ℕ) (R δ : ℝ) (t : ℕ) : ℝ :=
  min (Real.sqrt (4 * (d : ℝ) * Real.log (t : ℝ)))
      (Real.sqrt (4 * Real.log ((t : ℝ) * (N : ℝ)))) * tsV d R δ t + tsEll d R δ t

noncomputable def tsDesignMat {d N : ℕ} {Ω : Type}
    (b : ℕ → Fin N → Ω → Fin d → ℝ) (a : ℕ → Ω → Fin N)
    (t : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) +
    ∑ τ ∈ Finset.Ico 1 t, Matrix.vecMulVec (b τ (a τ ω) ω) (b τ (a τ ω) ω)

noncomputable def tsMuHat {d N : ℕ} {Ω : Type}
    (b : ℕ → Fin N → Ω → Fin d → ℝ) (r : ℕ → Fin N → Ω → ℝ)
    (a : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  (tsDesignMat b a t ω)⁻¹.mulVec
    (∑ τ ∈ Finset.Ico 1 t, (r τ (a τ ω) ω) • b τ (a τ ω) ω)

structure LinearContextualTS (d N T : ℕ) (R δ : ℝ)
    (Ω : Type) [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] where
  hd : 0 < d
  hN : 0 < N
  hR : 0 ≤ R
  hδ0 : 0 < δ
  hδ1 : δ < 1
  F : Filtration ℕ mΩ
  F' : Filtration ℕ mΩ
  hFF' : ∀ t, 1 ≤ t → t ≤ T → F (t - 1) ≤ F' (t - 1) ∧ F' (t - 1) ≤ F t
  μ : Fin d → ℝ
  hμ : dotProduct μ μ ≤ 1
  b : ℕ → Fin N → Ω → Fin d → ℝ
  hb_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i, Measurable[F (t - 1)] (b t i)
  hb_norm : ∀ t, 1 ≤ t → t ≤ T → ∀ i ω, dotProduct (b t i ω) (b t i ω) ≤ 1
  r : ℕ → Fin N → Ω → ℝ
  a : ℕ → Ω → Fin N
  ha_meas' : ∀ t, 1 ≤ t → t ≤ T → Measurable[F' (t - 1)] (a t)
  hr_obs_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[F t] (fun ω => r t (a t ω) ω)
  hr_obs_meas' : ∀ t, 1 ≤ t → t ≤ T → Measurable[F' t] (fun ω => r t (a t ω) ω)
  hr_sg : ∀ t, 1 ≤ t → t ≤ T → ∀ i,
    condSubGaussian P (F (t - 1)) (fun ω => r t i ω - dotProduct (b t i ω) μ) R
  hη_sg : ∀ t, 1 ≤ t → t ≤ T →
    condSubGaussian P (F' (t - 1)) (fun ω => r t (a t ω) ω - dotProduct (b t (a t ω) ω) μ) R
  aStar : ℕ → Ω → Fin N
  haStar_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[F (t - 1)] (aStar t)
  haStar_max : ∀ t, 1 ≤ t → t ≤ T → ∀ ω i,
    dotProduct (b t i ω) μ ≤ dotProduct (b t (aStar t ω) ω) μ
  hΔ_le_one : ∀ t, 1 ≤ t → t ≤ T → ∀ ω i,
    dotProduct (b t (aStar t ω) ω) μ - dotProduct (b t i ω) μ ≤ 1
  invSqrt : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ
  hinvSqrt_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[F (t - 1)] (invSqrt t)
  hinvSqrt_sq : ∀ t, 1 ≤ t → t ≤ T → ∀ ω,
    invSqrt t ω * (invSqrt t ω)ᵀ = (tsDesignMat b a t ω)⁻¹
  ζ : ℕ → Ω → Fin d → ℝ
  hζ_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[F t] (ζ t)
  hζ_law : ∀ t, 1 ≤ t → t ≤ T → P.map (ζ t) = stdGaussVec d
  hζ_indep : ∀ t, 1 ≤ t → t ≤ T →
    Indep (MeasurableSpace.comap (ζ t) inferInstance) (F (t - 1)) P
  v : ℕ → ℝ
  ha_max : ∀ t, 1 ≤ t → t ≤ T → ∀ ω i,
    dotProduct (b t i ω) (tsMuHat b r a t ω + v t • (invSqrt t ω).mulVec (ζ t ω)) ≤
    dotProduct (b t (a t ω) ω) (tsMuHat b r a t ω + v t • (invSqrt t ω).mulVec (ζ t ω))

noncomputable def tsMuTilde {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : Fin d → ℝ :=
  tsMuHat M.b M.r M.a t ω + M.v t • (M.invSqrt t ω).mulVec (M.ζ t ω)

noncomputable def tsTheta {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (i : Fin N) (ω : Ω) : ℝ :=
  dotProduct (M.b t i ω) (tsMuTilde M t ω)

noncomputable def tsS {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (i : Fin N) (ω : Ω) : ℝ :=
  symNorm (tsDesignMat M.b M.a t ω)⁻¹ (M.b t i ω)

noncomputable def tsDelta {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (i : Fin N) (ω : Ω) : ℝ :=
  dotProduct (M.b t (M.aStar t ω) ω) M.μ - dotProduct (M.b t i ω) M.μ

noncomputable def tsRegret {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : ℝ :=
  tsDelta M t (M.a t ω) ω

noncomputable def tsTotalRegret {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ w ∈ Finset.Icc 1 t, tsRegret M w ω

-- ============================================================
-- Corrected claim statements for the two disputed claims of A8192
-- ============================================================

-- claim_1 (Theorem 1, MAIN): matches the paper's stated domain R ≥ 0 and 1 ≤ T
-- (no unprinted R > 0 or T ≥ 2 restriction).
def claim_1 : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    ∃ C : ℝ, 0 < C ∧
      ∀ (d N T : ℕ), 1 ≤ d → 1 ≤ N → 1 ≤ T →
        ∀ (δ : ℝ), 0 < δ → δ < 1 →
          ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (M : LinearContextualTS d N T R δ Ω P),
            ((∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) ∨
             (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ T)) →
            P.real {ω |
              tsTotalRegret M T ω ≤
                C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
                  (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) ∧
              tsTotalRegret M T ω ≤
                C * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (N : ℝ)) *
                  (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))} ≥ 1 - δ

-- claim_2 (Lemma 9): matches the paper's printed statement without assuming A.IsHermitian.
-- Eigenvalues of A (and A') are expressed via factorization of the characteristic polynomial.
def claim_2 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (lam : Fin d → ℝ),
    A.charpoly = ∏ j : Fin d, (Polynomial.X - Polynomial.C (lam j)) →
    (∀ j : Fin d, 1 ≤ lam j) →
    ∃ (lam' : Fin d → ℝ),
      (A + Matrix.vecMulVec x x).charpoly = ∏ j : Fin d, (Polynomial.X - Polynomial.C (lam' j)) ∧
      (∀ j : Fin d, lam j ≤ lam' j) ∧
      dotProduct x (A⁻¹.mulVec x) ≤ 10 * ∑ j : Fin d, (lam' j - lam j) / lam j

-- ============================================================
-- Refutation of claim_1 (Theorem 1) at R = 0 with arbitrarily large T
-- ============================================================

private lemma condSubGaussian_zero {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ) :
    @condSubGaussian Ω mΩ P m (fun _ : Ω => (0 : ℝ)) 0 := by
  refine ⟨integrable_zero Ω ℝ P, ?_, fun lam => ⟨?_, ?_⟩⟩
  · rw [condExp_const (m := m) (m₀ := mΩ) (μ := P) hm (0 : ℝ)]; rfl
  · simp
  · simp only [mul_zero, Real.exp_zero, zero_pow two_ne_zero, zero_div]
    rw [condExp_const (m := m) (m₀ := mΩ) (μ := P) hm (1 : ℝ)]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  obtain ⟨C, hCpos, hC⟩ := h 0 le_rfl
  let m : ℕ := max 2 (Nat.ceil (120 * C) + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hmC : 120 * C < (m : ℝ) := by
    have h1 : Nat.ceil (120 * C) + 1 ≤ m := le_max_right _ _
    have h2 : (120 * C) ≤ (Nat.ceil (120 * C) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (120 * C) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h1
    linarith
  let T : ℕ := m ^ 4
  have hT2 : 2 ≤ T := by
    have : 2 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm2 4
    omega
  have hT1 : 1 ≤ T := by omega
  let δ : ℝ := 1 / 2
  let Ω := ℕ → Fin 2 → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ => stdGaussVec 2)
  let F : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k => ⨆ i ∈ Finset.Icc 1 k, MeasurableSpace.comap (fun ω : Ω => ω i) inferInstance
      mono' := fun i j hij => iSup₂_le fun i hi =>
        le_iSup₂_of_le i (Finset.Icc_subset_Icc_right hij hi) le_rfl
      le' := fun k => iSup₂_le fun i _ => Measurable.comap_le (measurable_pi_apply i) }
  let μ : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  -- At t = 1 both arms share context (1, 0), so no tie-breaking affects observations or regret.
  -- For t ≥ 2, arm 0 has context (1, 0) (mean 3/5) and arm 1 has context (3/5, 4/5) (mean 1).
  -- With R = 0 (zero exploration), μ̂(t) = (3(t-1)/(5t), 0) makes arm 0 the STRICT maximizer
  -- for every t ≥ 2, yielding deterministic total regret (2/5) * (T - 1) = Ω(T).
  let b : ℕ → Fin 2 → Ω → Fin 2 → ℝ :=
    fun t i _ => if t = 1 then ![1, 0] else if i = 0 then ![1, 0] else ![3 / 5, 4 / 5]
  let r : ℕ → Fin 2 → Ω → ℝ := fun t i ω => dotProduct (b t i ω) μ
  let a : ℕ → Ω → Fin 2 := fun _ _ => 0
  let aStar : ℕ → Ω → Fin 2 := fun _ _ => 1
  have hdes : ∀ t, 1 ≤ t → ∀ ω : Ω,
      tsDesignMat b a t ω = Matrix.diagonal ![(t : ℝ), 1] := by
    intro t ht ω
    have hb0 : ∀ τ ∈ Finset.Ico 1 t, b τ (a τ ω) ω = ![1, 0] := by
      intro τ _
      simp [b, a]
    ext i j
    simp only [tsDesignMat, Matrix.add_apply, Matrix.sum_apply]
    have hsum : ∑ τ ∈ Finset.Ico 1 t, Matrix.vecMulVec (b τ (a τ ω) ω) (b τ (a τ ω) ω) i j =
        ∑ _τ ∈ Finset.Ico 1 t, Matrix.vecMulVec (![1, 0] : Fin 2 → ℝ) ![1, 0] i j := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [hb0 τ hτ]
    rw [hsum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
    have : 1 + ((t - 1 : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast (show 1 + (t - 1) = t by omega)
    linarith
  have hmuhat : ∀ t, 1 ≤ t → ∀ ω : Ω,
      tsMuHat b r a t ω = ![(3 / 5 : ℝ) * ((t : ℝ) - 1) / (t : ℝ), 0] := by
    intro t ht ω
    have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
    have hinv : (Matrix.diagonal ![(t : ℝ), 1])⁻¹ = Matrix.diagonal ![(t : ℝ)⁻¹, 1] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht_ne]
    have hsum_vec : ∑ τ ∈ Finset.Ico 1 t, (r τ (a τ ω) ω) • b τ (a τ ω) ω =
        ![(3 / 5 : ℝ) * ((t : ℝ) - 1), 0] := by
      have hterm : ∀ τ ∈ Finset.Ico 1 t,
          (r τ (a τ ω) ω) • b τ (a τ ω) ω = ![(3 / 5 : ℝ), 0] := by
        intro τ _
        ext j
        have hbj : b τ (a τ ω) ω = ![1, 0] := by simp [b, a]
        have hrj : r τ (a τ ω) ω = 3 / 5 := by simp [r, hbj, μ, dotProduct, Fin.sum_univ_two]
        fin_cases j <;> simp [hbj, hrj]
      ext j
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
        exact_mod_cast Nat.cast_sub (R := ℝ) ht
      fin_cases j <;> simp [hsub, mul_comm]
    rw [tsMuHat, hdes t ht ω, hinv, hsum_vec]
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [ht_ne]
  let M : LinearContextualTS 2 2 T 0 δ Ω P :=
    { hd := by norm_num
      hN := by norm_num
      hR := le_rfl
      hδ0 := by norm_num [δ]
      hδ1 := by norm_num [δ]
      F := F
      F' := F
      hFF' := fun t _ _ => ⟨le_rfl, F.mono (Nat.sub_le t 1)⟩
      μ := μ
      hμ := by norm_num [μ, dotProduct, Fin.sum_univ_two]
      b := b
      hb_meas := fun _ _ _ _ => measurable_const
      hb_norm := fun t _ _ i _ => by
        by_cases ht1 : t = 1
        · subst ht1; norm_num [b, dotProduct, Fin.sum_univ_two]
        · fin_cases i <;> norm_num [b, ht1, dotProduct, Fin.sum_univ_two]
      r := r
      a := a
      ha_meas' := fun _ _ _ => measurable_const
      hr_obs_meas := fun _ _ _ => by simp only [r, a, b]; exact measurable_const
      hr_obs_meas' := fun _ _ _ => by simp only [r, a, b]; exact measurable_const
      hr_sg := fun t _ _ i => by
        have heq : (fun ω : Ω => r t i ω - dotProduct (b t i ω) μ) = fun _ => 0 := by
          ext ω; simp [r]
        rw [heq]; exact condSubGaussian_zero P (F (t - 1)) (F.le (t - 1))
      hη_sg := fun t _ _ => by
        have heq : (fun ω : Ω => r t (a t ω) ω - dotProduct (b t (a t ω) ω) μ) = fun _ => 0 := by
          ext ω; simp [r]
        rw [heq]; exact condSubGaussian_zero P (F (t - 1)) (F.le (t - 1))
      aStar := aStar
      haStar_meas := fun _ _ _ => measurable_const
      haStar_max := fun t _ _ _ i => by
        by_cases ht1 : t = 1
        · subst ht1; norm_num [b, aStar, μ, dotProduct, Fin.sum_univ_two]
        · fin_cases i <;> norm_num [b, aStar, ht1, μ, dotProduct, Fin.sum_univ_two]
      hΔ_le_one := fun t _ _ _ i => by
        by_cases ht1 : t = 1
        · subst ht1; norm_num [b, aStar, μ, dotProduct, Fin.sum_univ_two]
        · fin_cases i <;> norm_num [b, aStar, ht1, μ, dotProduct, Fin.sum_univ_two]
      invSqrt := fun t _ => Matrix.diagonal ![(Real.sqrt (t : ℝ))⁻¹, 1]
      hinvSqrt_meas := fun _ _ _ => measurable_const
      hinvSqrt_sq := fun t ht _ ω => by
        rw [hdes t ht ω]
        symm; apply Matrix.inv_eq_right_inv
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
        have hsq : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt ht_pos.le
        have hsq_ne : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [ht_pos.ne', hsq_ne]
        linarith [hsq]
      ζ := fun t ω => ω t
      hζ_meas := fun t ht _ =>
        Measurable.mono (comap_measurable (fun ω : Ω => ω t))
          (le_iSup₂_of_le t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩) le_rfl) le_rfl
      hζ_law := fun t _ _ => (measurePreserving_eval_infinitePi (fun _ : ℕ => stdGaussVec 2) t).map_eq
      hζ_indep := fun t ht _ => by
        have hi := iIndepFun_infinitePi (P := fun _ : ℕ => stdGaussVec 2)
          (X := fun _ (p : Fin 2 → ℝ) => p) (fun _ => measurable_id)
        have hdisj : Disjoint ({t} : Set ℕ) (Finset.Icc 1 (t - 1) : Set ℕ) := by
          rw [Set.disjoint_singleton_left, Finset.mem_coe, Finset.mem_Icc]; omega
        have hsub := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi.iIndep hdisj
        simpa only [iSup_singleton, Finset.mem_coe] using hsub
      v := fun _ => 0
      ha_max := fun t ht _ ω i => by
        simp only [zero_smul, add_zero]
        rw [hmuhat t ht ω]
        have hcoef : (0 : ℝ) ≤ ((t : ℝ) - 1) / (t : ℝ) := by
          have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          exact div_nonneg (by linarith) (by linarith)
        by_cases ht1 : t = 1
        · subst ht1; simp [b, a, dotProduct, Fin.sum_univ_two]
        · fin_cases i
          · simp [b, a, ht1]
          · simp only [b, a, ht1, ↓reduceIte, Fin.isValue, Fin.mk_one, one_ne_zero, dotProduct,
              Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              mul_zero, add_zero, one_mul]
            nlinarith [mul_nonneg (show (0 : ℝ) ≤ 3 / 5 by norm_num) hcoef,
              show (3 / 5 : ℝ) * ((t : ℝ) - 1) / (t : ℝ) = (3 / 5 : ℝ) * (((t : ℝ) - 1) / (t : ℝ)) by ring] }
  have hprob := hC 2 2 T (by norm_num) (by norm_num) hT1 δ (by norm_num [δ]) (by norm_num [δ])
    Ω P M (Or.inl (fun _ _ _ => by simp [tsV, M]))
  have hregret : ∀ ω : Ω, tsTotalRegret M T ω = (2 / 5 : ℝ) * ((T : ℝ) - 1) := by
    intro ω
    have hsplit : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
      ext w; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [tsTotalRegret, hsplit, Finset.sum_insert (by simp)]
    have h1 : tsRegret M 1 ω = 0 := by
      norm_num [tsRegret, tsDelta, M, b, a, aStar, μ, dotProduct, Fin.sum_univ_two]
    have hrest : ∀ w ∈ Finset.Icc 2 T, tsRegret M w ω = (2 / 5 : ℝ) := by
      intro w hw
      have hw2 : w ≠ 1 := by have := (Finset.mem_Icc.mp hw).1; omega
      norm_num [tsRegret, tsDelta, M, b, a, aStar, hw2, μ, dotProduct, Fin.sum_univ_two]
    rw [h1, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((T + 1 - 2 : ℕ) : ℝ) = (T : ℝ) - 1 := by
      have : T + 1 - 2 = T - 1 := by omega
      rw [this]
      exact_mod_cast Nat.cast_sub (R := ℝ) hT1
    rw [hcard, mul_comm]
  have hfail : ∀ ω : Ω,
      C * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
        (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) <
      tsTotalRegret M T ω := by
    intro ω
    rw [hregret ω]
    have hT_eq : (T : ℝ) = (m : ℝ) ^ 4 := by simp [T]
    have hsqrtT : Real.sqrt (T : ℝ) = (m : ℝ) ^ 2 := by
      rw [hT_eq, show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg _)]
    have hlogT : Real.log (T : ℝ) = 4 * Real.log (m : ℝ) := by
      rw [hT_eq, Real.log_pow]; ring
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
    have hlogm_le : Real.log (m : ℝ) ≤ (m : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hm_pos]
    have hlogδ : Real.log (1 / δ) ≤ Real.log (m : ℝ) := by
      rw [show (1 / δ : ℝ) = 2 by norm_num [δ]]
      exact Real.log_le_log (by norm_num) (by exact_mod_cast hm2)
    have hsqrt_log : Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)) ≤ 2 * Real.log (m : ℝ) := by
      rw [hlogT]
      have hprod : 4 * Real.log (m : ℝ) * Real.log (1 / δ) ≤ (2 * Real.log (m : ℝ)) ^ 2 := by
        nlinarith
      exact (Real.sqrt_le_sqrt hprod).trans (by rw [Real.sqrt_sq (by linarith)])
    have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
      have hsq : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ (2 : ℕ) ≤ (3 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((3 : ℝ) / 2)]
    have hlog_sum : Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)) ≤
        6 * (m : ℝ) := by
      linarith
    have hrhs_le : C * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
        (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) ≤
        18 * C * (m : ℝ) ^ 3 := by
      rw [hsqrtT]
      have h1 : C * (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ 2 ≤ C * 3 * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2pow hCpos.le) (sq_nonneg (m : ℝ))
      have h2 : 0 ≤ Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)) := by
        linarith [Real.sqrt_nonneg (Real.log (T : ℝ) * Real.log (1 / δ))]
      have h3 : 0 ≤ C * 3 * (m : ℝ) ^ 2 := by positivity
      calc C * (2 : ℝ) ^ ((3 : ℝ) / 2) * (m : ℝ) ^ 2 *
            (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))
          ≤ C * 3 * (m : ℝ) ^ 2 *
            (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) :=
              mul_le_mul_of_nonneg_right h1 h2
        _ ≤ C * 3 * (m : ℝ) ^ 2 * (6 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_sum h3
        _ = 18 * C * (m : ℝ) ^ 3 := by ring
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hm3_pos : (0 : ℝ) < (m : ℝ) ^ 3 := pow_pos hm_pos 3
    have hm4_ge : (2 : ℝ) ≤ (m : ℝ) ^ 4 := by nlinarith [sq_nonneg ((m : ℝ) - 2)]
    have hlt : 18 * C * (m : ℝ) ^ 3 < (2 / 5 : ℝ) * ((T : ℝ) - 1) := by
      rw [hT_eq]
      have hstep1 : 18 * C * (m : ℝ) ^ 3 < (3 / 20 : ℝ) * (m : ℝ) ^ 4 := by
        have : 18 * C < (3 / 20 : ℝ) * (m : ℝ) := by linarith
        nlinarith
      nlinarith
    exact lt_of_le_of_lt hrhs_le hlt
  have hempty : {ω : Ω |
      tsTotalRegret M T ω ≤
        C * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) ∧
      tsTotalRegret M T ω ≤
        C * (2 : ℝ) * Real.sqrt ((T : ℝ) * Real.log (2 : ℝ)) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hle _
    exact not_lt_of_ge hle (hfail ω)
  simp only [Nat.cast_ofNat] at hprob
  rw [hempty] at hprob
  simp only [Measure.real, measure_empty, ENNReal.toReal_zero, δ] at hprob
  norm_num at hprob

-- ============================================================
-- Refutation of claim_2 (Lemma 9) for non-symmetric diagonalizable A with ‖x‖ < 1
-- ============================================================

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  -- Non-symmetric diagonalizable matrix A with distinct real eigenvalues 1, 2 (both ≥ 1)
  -- and vector x with ‖x‖₂² = 1/2 < 1. The rank-one update A' = A + xxᵀ has characteristic
  -- polynomial X² - (7/2)X + 111/4 = (X - 7/4)² + 395/16, which has NO real eigenvalues at all.
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 100], ![0, 2]]
  let x : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]
  let lam : Fin 2 → ℝ := ![1, 2]
  have hcpA : A.charpoly = ∏ j : Fin 2, (Polynomial.X - Polynomial.C (lam j)) := by
    have htr : A.trace = 3 := by
      rw [Matrix.trace_fin_two]; simp [A]; norm_num
    have hdet : A.det = 2 := by
      rw [Matrix.det_fin_two]; simp [A]
    rw [Matrix.charpoly_fin_two, htr, hdet, Fin.prod_univ_two]
    simp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, map_one, map_ofNat]
    ring
  have hlam : ∀ j : Fin 2, 1 ≤ lam j := by
    intro j; fin_cases j <;> norm_num [lam]
  obtain ⟨lam', hcp', _, _⟩ := h 2 (by norm_num) A x lam hcpA hlam
  have hcpA' : (A + Matrix.vecMulVec x x).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (7 / 2 : ℝ) * Polynomial.X + Polynomial.C (111 / 4 : ℝ) := by
    have htr : (A + Matrix.vecMulVec x x).trace = 7 / 2 := by
      rw [Matrix.trace_fin_two]; simp [Matrix.add_apply, A, x]; norm_num
    have hdet : (A + Matrix.vecMulVec x x).det = 111 / 4 := by
      rw [Matrix.det_fin_two]; simp [Matrix.add_apply, A, x]; norm_num
    rw [Matrix.charpoly_fin_two, htr, hdet]
  have heval := congrArg (Polynomial.eval (lam' 0)) (hcpA'.symm.trans hcp')
  rw [Fin.prod_univ_two] at heval
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul] at heval
  nlinarith

end Audit.A9134
