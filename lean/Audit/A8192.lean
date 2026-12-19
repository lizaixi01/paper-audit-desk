import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8192

open MeasureTheory ProbabilityTheory Real Matrix
open scoped BigOperators ENNReal NNReal Matrix

-- Core Gaussian, quadratic form, and conditional sub-Gaussian helpers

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

def tsEmu {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : Prop :=
  ∀ i : Fin N,
    |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| ≤
      tsEll d R δ t * tsS M t i ω

def tsEtheta {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : Prop :=
  ∀ i : Fin N,
    |tsTheta M t i ω - dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω)| ≤
      min (Real.sqrt (4 * (d : ℝ) * Real.log (t : ℝ)))
          (Real.sqrt (4 * Real.log ((t : ℝ) * (N : ℝ)))) * M.v t * tsS M t i ω

def tsSaturated {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (i : Fin N) (ω : Ω) : Prop :=
  tsDelta M t i ω > tsG d N R δ t * tsS M t i ω

noncomputable def tsRegret {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : ℝ :=
  tsDelta M t (M.a t ω) ω

noncomputable def tsTotalRegret {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ w ∈ Finset.Icc 1 t, tsRegret M w ω

noncomputable def tsRegretPrime {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : ℝ :=
  by classical exact if tsEmu M t ω then tsRegret M t ω else 0

noncomputable def tsX {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : ℝ :=
  tsRegretPrime M t ω - (3 * tsG d N R δ t / tsProbP) * tsS M t (M.a t ω) ω -
    (2 * tsG d N R δ t) / (tsProbP * (t : ℝ) ^ 2)

noncomputable def tsY {d N T : ℕ} {R δ : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ w ∈ Finset.Icc 1 t, tsX M w ω

-- Claim statements (all 10 active numbered theorems and lemmas)

def claim_1 : Prop :=
  ∀ R : ℝ, 0 < R →
    ∃ C : ℝ, 0 < C ∧
      ∀ (d N T : ℕ), 1 ≤ d → 1 ≤ N → 2 ≤ T →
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

def claim_2 : Prop :=
  ∀ (d N T : ℕ) (R δ : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P),
    (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) →
    ∀ t, 1 ≤ t → t ≤ T →
      P.real {ω | tsEmu M t ω} ≥ 1 - δ / (t : ℝ) ^ 2 ∧
      ∀ᵐ ω ∂P, P[Set.indicator {ω' | tsEtheta M t ω'} 1 | M.F (t - 1)] ω ≥ 1 - 1 / (t : ℝ) ^ 2

def claim_3 : Prop :=
  ∀ (d N T : ℕ) (R δ : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P),
    (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) →
    ∀ t, 1 ≤ t → t ≤ T →
      ∀ᵐ ω ∂P, tsEmu M t ω →
        P[Set.indicator {ω' |
            tsTheta M t (M.aStar t ω') ω' > dotProduct (M.b t (M.aStar t ω') ω') M.μ} 1
          | M.F (t - 1)] ω ≥ tsProbP

def claim_4 : Prop :=
  ∀ (d N T : ℕ) (R δ : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P),
    (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) →
    ∀ t, 1 ≤ t → t ≤ T →
      ∀ᵐ ω ∂P, tsEmu M t ω →
        P[Set.indicator {ω' | ¬ tsSaturated M t (M.a t ω') ω'} 1 | M.F (t - 1)] ω ≥
          tsProbP - 1 / (t : ℝ) ^ 2

def claim_5 : Prop :=
  ∀ (d N T : ℕ) (R δ : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P),
    (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) →
    ∀ t, 1 ≤ t → t ≤ T →
      ∀ᵐ ω ∂P, tsEmu M t ω →
        P[fun ω' => tsDelta M t (M.a t ω') ω' | M.F (t - 1)] ω ≤
          (3 * tsG d N R δ t / tsProbP) *
            P[fun ω' => tsS M t (M.a t ω') ω' | M.F (t - 1)] ω +
          (2 * tsG d N R δ t) / (tsProbP * (t : ℝ) ^ 2)

def claim_6 : Prop :=
  ∀ (d N T : ℕ) (R δ : ℝ)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P),
    (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) →
    (∀ t, t ≤ T → StronglyMeasurable[M.F t] (tsY M t)) ∧
    (∀ t, t ≤ T → Integrable (tsY M t) P) ∧
    (∀ t, 1 ≤ t → t ≤ T → P[fun ω => tsY M t ω - tsY M (t - 1) ω | M.F (t - 1)] ≤ᵐ[P] 0)

def claim_7 : Prop :=
  ∀ (m σ z : ℝ), 0 < σ → 1 ≤ z →
    1 / (2 * Real.sqrt Real.pi * z) * Real.exp (-(z ^ 2) / 2) ≤
      (gaussianReal m (Real.toNNReal (σ ^ 2))).real {x | |x - m| > z * σ} ∧
    (gaussianReal m (Real.toNNReal (σ ^ 2))).real {x | |x - m| > z * σ} ≤
      1 / (Real.sqrt Real.pi * z) * Real.exp (-(z ^ 2) / 2)

private lemma isHermitian_vecMulVec_self' {d : ℕ} (x : Fin d → ℝ) :
    (Matrix.vecMulVec x x).IsHermitian := by
  rw [Matrix.IsHermitian]; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

private lemma infinitePi_map_fin_shift {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).map (fun (ω : ℕ → α) (i : Fin n) => ω (i.val + 1)) =
      Measure.pi (fun _ : Fin n => μ) := by
  let I : Finset ℕ := Finset.Icc 1 n
  let e : I ≃ Fin n :=
    { toFun := fun k => ⟨k.val - 1, by have := Finset.mem_Icc.mp k.2; omega⟩
      invFun := fun i => ⟨i.val + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      left_inv := fun k => by ext; have := Finset.mem_Icc.mp k.2; simp; omega
      right_inv := fun i => by ext; simp }
  have hcomp : (fun (ω : ℕ → α) (i : Fin n) => ω (i.val + 1)) =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) e) ∘ I.restrict := by
    ext ω i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  have hg_meas : Measurable (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) e) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin n => α) e).measurable
  rw [hcomp, ← Measure.map_map hg_meas (Finset.measurable_restrict I),
    Measure.infinitePi_map_restrict]
  exact (measurePreserving_piCongrLeft (fun _ : Fin n => μ) e).map_eq

def claim_8 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ ‹MeasurableSpace Ω›) (Y : ℕ → Ω → ℝ) (c : ℕ → ℝ) (T : ℕ) (a : ℝ),
    (∀ t, t ≤ T → StronglyMeasurable[F t] (Y t)) →
    (∀ t, t ≤ T → Integrable (Y t) P) →
    (∀ t, 1 ≤ t → t ≤ T → P[fun ω => Y t ω - Y (t - 1) ω | F (t - 1)] ≤ᵐ[P] 0) →
    (∀ t, 1 ≤ t → t ≤ T → ∀ ω, |Y t ω - Y (t - 1) ω| ≤ c t) →
    0 ≤ a →
    P.real {ω | Y T ω - Y 0 ω ≥ a} ≤
      Real.exp (-((a : ℝ) ^ (2 : ℕ)) / ((2 : ℝ) * ∑ t ∈ Finset.Icc 1 T, (c t) ^ (2 : ℕ)))

def claim_9 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F' : Filtration ℕ ‹MeasurableSpace Ω›) (mVec : ℕ → Ω → Fin d → ℝ)
    (η : ℕ → Ω → ℝ) (R : ℝ),
    0 ≤ R →
    (∀ t, 1 ≤ t → Measurable[F' (t - 1)] (mVec t)) →
    (∀ t, 1 ≤ t → Measurable[F' t] (η t)) →
    (∀ t, 1 ≤ t → condSubGaussian P (F' (t - 1)) (η t) R) →
    ∀ (δ' : ℝ), 0 < δ' → ∀ (t : ℕ),
      let ξ : Ω → Fin d → ℝ := fun ω => ∑ τ ∈ Finset.Icc 1 t, (η τ ω) • mVec τ ω
      let Mmat : Ω → Matrix (Fin d) (Fin d) ℝ :=
        fun ω => (1 : Matrix (Fin d) (Fin d) ℝ) +
          ∑ τ ∈ Finset.Icc 1 t, Matrix.vecMulVec (mVec τ ω) (mVec τ ω)
      P.real {ω | symNorm (Mmat ω)⁻¹ (ξ ω) ≤
        R * Real.sqrt ((d : ℝ) * Real.log (((t : ℝ) + 1) / δ'))} ≥ 1 - δ'

def claim_10 : Prop :=
  ∀ (d : ℕ), 1 ≤ d →
  ∀ (A : Matrix (Fin d) (Fin d) ℝ) (x : Fin d → ℝ) (hA : A.IsHermitian),
    (∀ j : Fin d, 1 ≤ hA.eigenvalues j) →
    ∃ (lam lam' : Fin d → ℝ) (e e' : Fin d ≃ Fin d),
      (∀ j, lam j = hA.eigenvalues (e j)) ∧
      (∀ j, lam' j = (hA.add (isHermitian_vecMulVec_self' x)).eigenvalues (e' j)) ∧
      (∀ j, lam j ≤ lam' j) ∧
      dotProduct x (A⁻¹.mulVec x) ≤ 10 * ∑ j : Fin d, (lam' j - lam j) / lam j

-- ============================================================
-- Part 1: Elementary Gaussian tail bounds (proves claim_7)
-- ============================================================

private lemma stdGauss_pdf_eq (x : ℝ) :
    gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [gaussianPDFReal, mul_comm, neg_div]

private lemma gaussian_right_tail_le_exp_half (z : ℝ) (hz : 0 < z) :
    (gaussianReal 0 1).real (Set.Ioi z) ≤
      (1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2) := by
  have h1 : (gaussianReal 0 1).real (Set.Ioi z) =
      ∫ x in Set.Ioi z, gaussianPDFReal 0 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi z)]
    exact ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))
  rw [h1]
  have hg_int : IntegrableOn (fun x => (x / z) * gaussianPDFReal 0 1 x) (Set.Ioi z) volume := by
    have h_deriv : ∀ x : ℝ, HasDerivAt (fun u => -gaussianPDFReal 0 1 u)
        (x * gaussianPDFReal 0 1 x) x := by
      intro x
      simp only [stdGauss_pdf_eq]
      have hd1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg.div_const 2)
        convert this using 1; ring
      have hd2 := (hd1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
      convert hd2 using 1; ring
    have h_lim : Filter.Tendsto (fun u => -gaussianPDFReal 0 1 u) Filter.atTop (nhds 0) := by
      simp only [stdGauss_pdf_eq]
      have hsq : Filter.Tendsto (fun u : ℝ => -(u ^ 2) / 2) Filter.atTop Filter.atBot := by
        have h1' : Filter.Tendsto (fun u : ℝ => u ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num)
        exact (Filter.tendsto_neg_atTop_atBot.comp h1').atBot_div_const (by norm_num)
      have := ((Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
      simpa using this
    have hi : IntegrableOn (fun x => x * gaussianPDFReal 0 1 x) (Set.Ioi z) volume :=
      integrableOn_Ioi_deriv_of_nonneg (h_deriv z).continuousAt.continuousWithinAt
        (fun x _ => h_deriv x)
        (fun x hx => mul_nonneg (le_trans hz.le hx.le) (gaussianPDFReal_nonneg 0 1 x))
        h_lim
    have hrew : (fun x => (x / z) * gaussianPDFReal 0 1 x) =
        fun x => z⁻¹ * (x * gaussianPDFReal 0 1 x) := by ext x; ring
    rw [hrew]; exact hi.const_mul z⁻¹
  have hf_int : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi z) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have h_le : ∫ x in Set.Ioi z, gaussianPDFReal 0 1 x ≤
      ∫ x in Set.Ioi z, (x / z) * gaussianPDFReal 0 1 x := by
    apply setIntegral_mono_on hf_int hg_int measurableSet_Ioi
    intro x hx
    have hxz : 1 ≤ x / z := (one_le_div hz).mpr (le_of_lt hx)
    nlinarith [gaussianPDFReal_nonneg 0 1 x]
  have h_eval : ∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 z := by
    have h_deriv : ∀ x : ℝ, HasDerivAt (fun u => -gaussianPDFReal 0 1 u)
        (x * gaussianPDFReal 0 1 x) x := by
      intro x
      simp only [stdGauss_pdf_eq]
      have hd1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg.div_const 2)
        convert this using 1; ring
      have hd2 := (hd1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
      convert hd2 using 1; ring
    have h_lim : Filter.Tendsto (fun u => -gaussianPDFReal 0 1 u) Filter.atTop (nhds 0) := by
      simp only [stdGauss_pdf_eq]
      have hsq : Filter.Tendsto (fun u : ℝ => -(u ^ 2) / 2) Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num))).atBot_div_const
          (by norm_num)
      simpa using ((Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹).neg
    have hres := integral_Ioi_of_hasDerivAt_of_nonneg'
      (fun x _ => h_deriv x)
      (fun x hx => mul_nonneg (le_trans hz.le hx.le) (gaussianPDFReal_nonneg 0 1 x))
      h_lim
    linarith
  calc ∫ x in Set.Ioi z, gaussianPDFReal 0 1 x
      ≤ ∫ x in Set.Ioi z, (x / z) * gaussianPDFReal 0 1 x := h_le
    _ = z⁻¹ * ∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x := by
        rw [← integral_const_mul]; congr 1; ext x; ring
    _ = z⁻¹ * gaussianPDFReal 0 1 z := by rw [h_eval]
    _ = (1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2) := by
        rw [stdGauss_pdf_eq]; ring

private lemma gaussian_right_tail_ge (z : ℝ) (hz : 0 < z) :
    (z / (z ^ 2 + 1)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2) ≤
      (gaussianReal 0 1).real (Set.Ioi z) := by
  have h1 : (gaussianReal 0 1).real (Set.Ioi z) =
      ∫ x in Set.Ioi z, gaussianPDFReal 0 1 x := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioi z)]
    exact ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x))
  rw [h1]
  -- exact derivative of -(u/(u^2+1)) e^{-u^2/2} is (u^4 + 2u^2 - 1)/(u^2+1)^2 * pdf <= pdf
  have h_deriv_true : ∀ x : ℝ, HasDerivAt
      (fun u => -(u / (u ^ 2 + 1)) * gaussianPDFReal 0 1 u)
      ((x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 x) x := by
    intro x
    simp only [stdGauss_pdf_eq]
    have hpos : x ^ 2 + 1 ≠ 0 := by positivity
    have hd_rat : HasDerivAt (fun u : ℝ => -(u / (u ^ 2 + 1)))
        (-((1 * (x ^ 2 + 1) - x * (2 * x)) / (x ^ 2 + 1) ^ 2)) x := by
      have hden : HasDerivAt (fun u : ℝ => u ^ 2 + 1) (2 * x) x := by
        simpa using (hasDerivAt_pow 2 x).add_const 1
      exact ((hasDerivAt_id x).div hden hpos).neg
    have hd_exp : HasDerivAt (fun u : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2) / 2))
        (-x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))) x := by
      have hd1 : HasDerivAt (fun u : ℝ => -(u ^ 2) / 2) (-x) x := by
        convert (hasDerivAt_pow 2 x).neg.div_const 2 using 1; ring
      convert hd1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring
    convert hd_rat.mul hd_exp using 1
    field_simp [hpos]; ring
  have h_lim : Filter.Tendsto (fun u => -(u / (u ^ 2 + 1)) * gaussianPDFReal 0 1 u)
      Filter.atTop (nhds 0) := by
    have hrat : Filter.Tendsto (fun u : ℝ => -(u / (u ^ 2 + 1))) Filter.atTop (nhds 0) := by
      apply squeeze_zero_norm' (a := fun u : ℝ => u⁻¹)
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
        rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
        rw [div_le_iff₀ (by positivity)]
        have : u⁻¹ * (u ^ 2 + 1) = u + u⁻¹ := by field_simp
        linarith [show 0 < u⁻¹ by positivity]
      · exact tendsto_inv_atTop_zero
    have hpdf : Filter.Tendsto (fun u : ℝ => gaussianPDFReal 0 1 u) Filter.atTop (nhds 0) := by
      simp only [stdGauss_pdf_eq]
      have hsq : Filter.Tendsto (fun u : ℝ => -(u ^ 2) / 2) Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp (Filter.tendsto_pow_atTop (by norm_num))).atBot_div_const
          (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    simpa using hrat.mul hpdf
  have hf_int : IntegrableOn (gaussianPDFReal 0 1) (Set.Ioi z) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hg_int : IntegrableOn
      (fun x => (x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 x)
      (Set.Ioi z) volume := by
    apply hf_int.mono'
    · have hc1 : Continuous fun x : ℝ => (x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 := by
        exact (by fun_prop : Continuous fun x : ℝ => x ^ 4 + 2 * x ^ 2 - 1).div
          (by fun_prop : Continuous fun x : ℝ => (x ^ 2 + 1) ^ 2) (fun x => by positivity)
      have hc2 : Continuous (gaussianPDFReal 0 1) := by
        have heq : gaussianPDFReal 0 1 =
            fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) :=
          funext stdGauss_pdf_eq
        rw [heq]; fun_prop
      exact (hc1.mul hc2).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
      have hb : |(x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2| ≤ 1 := by
        rw [abs_le]
        constructor
        · rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg x]
        · rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg x]
      nlinarith [gaussianPDFReal_nonneg 0 1 x]
  have h_ftc : ∫ x in Set.Ioi z,
      (x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 x =
      (z / (z ^ 2 + 1)) * gaussianPDFReal 0 1 z := by
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ => h_deriv_true x) hg_int h_lim
    linarith
  have h_le : ∫ x in Set.Ioi z,
      (x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 * gaussianPDFReal 0 1 x ≤
      ∫ x in Set.Ioi z, gaussianPDFReal 0 1 x := by
    apply setIntegral_mono_on hg_int hf_int measurableSet_Ioi
    intro x _
    have hb : (x ^ 4 + 2 * x ^ 2 - 1) / (x ^ 2 + 1) ^ 2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg x]
    nlinarith [gaussianPDFReal_nonneg 0 1 x]
  rw [h_ftc, stdGauss_pdf_eq] at h_le
  convert h_le using 1; ring

private lemma gaussian_abs_tail_eq (z : ℝ) (hz : 0 < z) :
    (gaussianReal 0 1).real {x | |x| > z} = 2 * (gaussianReal 0 1).real (Set.Ioi z) := by
  have hsplit : {x : ℝ | |x| > z} = Set.Ioi z ∪ Set.Iio (-z) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
    constructor
    · rintro (h | h)
      · left; exact h
      · right; linarith
    · rintro (h | h)
      · left; exact h
      · right; linarith
  have hdisj : Disjoint (Set.Ioi z) (Set.Iio (-z)) :=
    Set.disjoint_left.mpr (fun x h1 h2 => by linarith [Set.mem_Ioi.mp h1, Set.mem_Iio.mp h2])
  rw [hsplit, measureReal_union hdisj measurableSet_Iio]
  have hsym : (gaussianReal 0 1).real (Set.Iio (-z)) = (gaussianReal 0 1).real (Set.Ioi z) := by
    have hmap : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [Measure.real, Measure.real]
    congr 1
    conv_rhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1; ext x; simp
  linarith

private lemma gaussian_abs_tail_lower (z : ℝ) (hz : 0 < z) :
    Real.sqrt (2 / Real.pi) * (z / (z ^ 2 + 1)) * Real.exp (-(z ^ 2) / 2) ≤
      (gaussianReal 0 1).real {x | |x| > z} := by
  rw [gaussian_abs_tail_eq z hz]
  have h := gaussian_right_tail_ge z hz
  have hsq : 2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    have : 2 / Real.pi * (2 * Real.pi) = 4 := by field_simp; ring
    rw [this]; norm_num
  have hlhs : Real.sqrt (2 / Real.pi) * (z / (z ^ 2 + 1)) * Real.exp (-(z ^ 2) / 2) =
      2 * ((z / (z ^ 2 + 1)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(z ^ 2) / 2)) := by
    rw [← hsq]; ring
  linarith

private lemma gaussian_abs_tail_upper (z : ℝ) (hz : 0 < z) :
    (gaussianReal 0 1).real {x | |x| > z} ≤
      (Real.sqrt (2 / Real.pi) / z) * Real.exp (-(z ^ 2) / 2) := by
  rw [gaussian_abs_tail_eq z hz]
  have h := gaussian_right_tail_le_exp_half z hz
  have hsq : 2 / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne']
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 / Real.pi)]
    have : 2 / Real.pi * (2 * Real.pi) = 4 := by field_simp; ring
    rw [this]; norm_num
  have hrhs : (Real.sqrt (2 / Real.pi) / z) * Real.exp (-(z ^ 2) / 2) =
      2 * ((1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2)) := by
    rw [← hsq]; ring
  linarith

private lemma gaussian_right_tail_ge_p :
    tsProbP ≤ (gaussianReal 0 1).real (Set.Ioi 1) := by
  have h1 := gaussian_right_tail_ge 1 one_pos
  have h_le : tsProbP ≤
      ((1 : ℝ) / (1 ^ 2 + 1)) * (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(1 ^ 2) / 2) := by
    unfold tsProbP
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsq2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul (by norm_num) Real.pi
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : (2 : ℝ) ≤ 2 ^ 2 := by norm_num
      exact (Real.sqrt_le_left (by norm_num)).mpr this
    have hexp : Real.exp (-(1 : ℝ) / 2) ≥ (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by norm_num)
    rw [hsq2]
    have hpos1 : 0 < Real.exp 1 := Real.exp_pos 1
    have hpos2 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
    have hpos3 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    calc 1 / (4 * Real.exp 1 * Real.sqrt Real.pi)
        = (1 / 2) * (1 / (2 * Real.sqrt Real.pi)) * (Real.exp 1)⁻¹ := by field_simp; ring
      _ ≤ (1 / 2) * (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) * Real.exp (-(1 : ℝ) / 2) := by
          apply mul_le_mul
          · apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          · exact hexp
          · positivity
          · positivity
      _ = ((1 : ℝ) / (1 ^ 2 + 1)) * (1 / (Real.sqrt 2 * Real.sqrt Real.pi)) *
            Real.exp (-(1 ^ 2) / 2) := by norm_num
  linarith

-- Refutation of claim_7 (Lemma 6, lem:gauss): off by sqrt 2 at z = 2
theorem refute_claim_7 : ¬ claim_7 := by
  intro h
  have h2 := (h 0 1 2 one_pos (by norm_num)).2
  have hlo := gaussian_abs_tail_lower 2 (by norm_num)
  have hvar : Real.toNNReal ((1 : ℝ) ^ 2) = 1 := by norm_num
  rw [hvar] at h2
  have hset : {x : ℝ | |x - 0| > 2 * 1} = {x : ℝ | |x| > 2} := by ext x; simp
  rw [hset] at h2
  have hineq : Real.sqrt (2 / Real.pi) * (2 / (2 ^ 2 + 1)) * Real.exp (-(2 ^ 2) / 2) ≤
      1 / (Real.sqrt Real.pi * 2) * Real.exp (-(2 ^ 2) / 2) := le_trans hlo h2
  have hexp_pos : 0 < Real.exp (-(2 ^ 2) / 2) := Real.exp_pos _
  have hcancel : Real.sqrt (2 / Real.pi) * (2 / 5) ≤ 1 / (Real.sqrt Real.pi * 2) := by
    have hle := le_of_mul_le_mul_right hineq hexp_pos
    have hl : Real.sqrt (2 / Real.pi) * (2 / (2 ^ 2 + 1)) = Real.sqrt (2 / Real.pi) * (2 / 5) := by norm_num
    rw [hl] at hle; exact hle
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
    Real.sqrt_div (by norm_num) Real.pi
  rw [hsq] at hcancel
  have hsqp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hmul : Real.sqrt 2 * (2 / 5) ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcancel hsqp.le
    have hl : Real.sqrt 2 / Real.sqrt Real.pi * (2 / 5) * Real.sqrt Real.pi =
        Real.sqrt 2 * (2 / 5) := by field_simp
    have hr : 1 / (Real.sqrt Real.pi * 2) * Real.sqrt Real.pi = 1 / 2 := by field_simp
    rw [hl, hr] at h1; exact h1
  have hsq2 : 1.25 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

-- ============================================================
-- Part 2: Azuma-Hoeffding inequality (proves claim_8)
-- ============================================================

private lemma exp_le_cosh_add_sinh {x c lam : ℝ} (hc : 0 < c) (hx : |x| ≤ c) :
    Real.exp (lam * x) ≤ Real.cosh (lam * c) + (x / c) * Real.sinh (lam * c) := by
  have hx' := abs_le.mp hx
  have ht0 : 0 ≤ (x + c) / (2 * c) := div_nonneg (by linarith) (by positivity)
  have ht1 : 0 ≤ (c - x) / (2 * c) := div_nonneg (by linarith) (by positivity)
  have hsum : (x + c) / (2 * c) + (c - x) / (2 * c) = 1 := by field_simp; ring
  have harg : lam * x = ((x + c) / (2 * c)) * (lam * c) + ((c - x) / (2 * c)) * (-(lam * c)) := by
    field_simp; ring
  calc Real.exp (lam * x)
      = Real.exp (((x + c) / (2 * c)) * (lam * c) + ((c - x) / (2 * c)) * (-(lam * c))) := by
          rw [harg]
    _ ≤ ((x + c) / (2 * c)) * Real.exp (lam * c) +
          ((c - x) / (2 * c)) * Real.exp (-(lam * c)) :=
          convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ht0 ht1 hsum
    _ = Real.cosh (lam * c) + (x / c) * Real.sinh (lam * c) := by
          rw [Real.cosh_eq, Real.sinh_eq]; field_simp; ring

private lemma azuma_mgf_step {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    {X : Ω → ℝ} {c lam : ℝ} (hlam : 0 ≤ lam)
    (hX_int : Integrable X P)
    (hX_cond : P[X | m] ≤ᵐ[P] 0)
    (hX_bdd : ∀ ω, |X ω| ≤ c) :
    P[fun ω => Real.exp (lam * X ω) | m] ≤ᵐ[P] fun _ => Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  haveI : SigmaFinite (P.trim hm) := (isFiniteMeasure_trim hm).toSigmaFinite
  have hne : Nonempty Ω := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h1 := measure_univ (μ := P)
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1
    exact zero_ne_one h1
  have hc0 : 0 ≤ c := le_trans (abs_nonneg (X (Classical.choice hne))) (hX_bdd _)
  by_cases hc : c = 0
  · subst hc
    have hX0 : ∀ ω, X ω = 0 := fun ω => abs_nonpos_iff.mp (hX_bdd ω)
    have : (fun ω => Real.exp (lam * X ω)) = fun _ => (1 : ℝ) := by
      ext ω; simp [hX0 ω]
    rw [this]
    have hc1 : P[fun _ : Ω => (1 : ℝ) | m] = fun _ => (1 : ℝ) := condExp_const hm (1 : ℝ)
    rw [hc1]
    filter_upwards with ω; norm_num
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have hexp_int : Integrable (fun ω => Real.exp (lam * X ω)) P := by
      apply (integrable_const (Real.exp (lam * c))).mono'
      · exact Real.continuous_exp.comp_aestronglyMeasurable (hX_int.aestronglyMeasurable.const_mul lam)
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [le_of_abs_le (hX_bdd ω)])
    have hrhs_int : Integrable (fun ω => Real.cosh (lam * c) + (X ω / c) * Real.sinh (lam * c)) P :=
      (integrable_const _).add ((hX_int.div_const c).mul_const _)
    have h1 := condExp_mono (m := m) hexp_int hrhs_int
      (Filter.Eventually.of_forall (fun ω => exp_le_cosh_add_sinh hcpos (hX_bdd ω)))
    have h2 : P[fun ω => Real.cosh (lam * c) + (X ω / c) * Real.sinh (lam * c) | m] =ᵐ[P]
        fun ω => Real.cosh (lam * c) + (Real.sinh (lam * c) / c) * P[X | m] ω := by
      have ha := condExp_add (integrable_const (Real.cosh (lam * c)))
        ((hX_int.div_const c).mul_const (Real.sinh (lam * c))) m
      rw [condExp_const hm] at ha
      have hb : P[fun ω => (X ω / c) * Real.sinh (lam * c) | m] =ᵐ[P]
          fun ω => (Real.sinh (lam * c) / c) * P[X | m] ω := by
        have heq : (fun ω => (X ω / c) * Real.sinh (lam * c)) =
            (Real.sinh (lam * c) / c) • X := by ext ω; simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [heq]
        filter_upwards [condExp_smul (Real.sinh (lam * c) / c) X m (μ := P)] with ω hω
        simpa only [Pi.smul_apply, smul_eq_mul] using hω
      filter_upwards [ha, hb] with ω hωa hωb
      change P[(fun ω' => Real.cosh (lam * c)) + (fun ω' => (X ω' / c) * Real.sinh (lam * c)) | m] ω = _
      rw [hωa]; simp only [Pi.add_apply, hωb]
    have hsinh : 0 ≤ Real.sinh (lam * c) / c :=
      div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg hlam hcpos.le)) hcpos.le
    have hcosh := Real.cosh_le_exp_half_sq (lam * c)
    filter_upwards [h1, h2, hX_cond] with ω hω1 hω2 hωc
    have hωc' : P[X | m] ω ≤ 0 := hωc
    calc P[fun ω => Real.exp (lam * X ω) | m] ω
        ≤ Real.cosh (lam * c) + (Real.sinh (lam * c) / c) * P[X | m] ω := by linarith
      _ ≤ Real.cosh (lam * c) := by nlinarith
      _ ≤ Real.exp ((lam * c) ^ 2 / 2) := hcosh
      _ = Real.exp (lam ^ 2 * c ^ 2 / 2) := by ring_nf

private lemma azuma_exp_integral_le {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ ‹MeasurableSpace Ω›)
    (Y : ℕ → Ω → ℝ) (c : ℕ → ℝ) (T : ℕ) (lam : ℝ) (hlam : 0 ≤ lam)
    (hY_meas : ∀ t, t ≤ T → StronglyMeasurable[F t] (Y t))
    (hY_int : ∀ t, t ≤ T → Integrable (Y t) P)
    (hY_sup : ∀ t, 1 ≤ t → t ≤ T → P[fun ω => Y t ω - Y (t - 1) ω | F (t - 1)] ≤ᵐ[P] 0)
    (hY_bdd : ∀ t, 1 ≤ t → t ≤ T → ∀ ω, |Y t ω - Y (t - 1) ω| ≤ c t) :
    ∫ ω, Real.exp (lam * (Y T ω - Y 0 ω)) ∂P ≤
      Real.exp (lam ^ 2 * (∑ t ∈ Finset.Icc 1 T, (c t) ^ 2) / 2) := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hdiff_bdd : ∀ ω, |Y (k + 1) ω - Y 0 ω| ≤ ∑ t ∈ Finset.Icc 1 (k + 1), c t := by
      intro ω
      have htel : ∀ n, Y n ω - Y 0 ω = ∑ t ∈ Finset.Icc 1 n, (Y t ω - Y (t - 1) ω) := by
        intro n; induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_Icc_succ_top (by omega), ← ihm]
          simp only [Nat.add_sub_cancel]; ring
      rw [htel (k + 1)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun t ht => hY_bdd t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 ω))
    have hprev_bdd : ∀ ω, |Y k ω - Y 0 ω| ≤ ∑ t ∈ Finset.Icc 1 k, c t := by
      intro ω
      have htel : ∀ n, Y n ω - Y 0 ω = ∑ t ∈ Finset.Icc 1 n, (Y t ω - Y (t - 1) ω) := by
        intro n; induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_Icc_succ_top (by omega), ← ihm]
          simp only [Nat.add_sub_cancel]; ring
      rw [htel k]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun t ht => hY_bdd t (Finset.mem_Icc.mp ht).1 (by have := (Finset.mem_Icc.mp ht).2; omega) ω))
    have hprev_meas : StronglyMeasurable[F k] (fun ω => Real.exp (lam * (Y k ω - Y 0 ω))) := by
      have hy0 : StronglyMeasurable[F k] (Y 0) :=
        (hY_meas 0 (by omega)).mono (F.mono (Nat.zero_le k))
      exact Real.continuous_exp.comp_stronglyMeasurable (((hY_meas k (by omega)).sub hy0).const_mul lam)
    have hprev_int : Integrable (fun ω => Real.exp (lam * (Y k ω - Y 0 ω))) P := by
      apply (integrable_const (Real.exp (lam * ∑ t ∈ Finset.Icc 1 k, c t))).mono'
      · exact (hprev_meas.mono (F.le k)).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [le_of_abs_le (hprev_bdd ω)])
    have hstep_meas : StronglyMeasurable[F (k + 1)] (fun ω => Real.exp (lam * (Y (k + 1) ω - Y k ω))) :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((hY_meas (k + 1) le_rfl).sub
          ((hY_meas k (by omega)).mono (F.mono (Nat.le_succ k)))).const_mul lam)
    have hstep_int : Integrable (fun ω => Real.exp (lam * (Y (k + 1) ω - Y k ω))) P := by
      apply (integrable_const (Real.exp (lam * c (k + 1)))).mono'
      · exact (hstep_meas.mono (F.le (k + 1))).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_abs_le (hY_bdd (k + 1) (by omega) le_rfl ω)) hlam)
    have hprod_int : Integrable (fun ω =>
        Real.exp (lam * (Y k ω - Y 0 ω)) * Real.exp (lam * (Y (k + 1) ω - Y k ω))) P := by
      apply (integrable_const (Real.exp (lam * ∑ t ∈ Finset.Icc 1 (k + 1), c t))).mono'
      · exact ((hprev_meas.mono (F.le k)).mul (hstep_meas.mono (F.le (k + 1)))).aestronglyMeasurable
      · filter_upwards with ω
        rw [← Real.exp_add, show lam * (Y k ω - Y 0 ω) + lam * (Y (k + 1) ω - Y k ω) =
            lam * (Y (k + 1) ω - Y 0 ω) by ring, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [le_of_abs_le (hdiff_bdd ω)])
    have hstep_cond := azuma_mgf_step P (F k) (F.le k) hlam
      ((hY_int (k + 1) le_rfl).sub (hY_int k (by omega)))
      (hY_sup (k + 1) (by omega) le_rfl)
      (hY_bdd (k + 1) (by omega) le_rfl)
    have hpull : P[fun ω => Real.exp (lam * (Y k ω - Y 0 ω)) *
        Real.exp (lam * (Y (k + 1) ω - Y k ω)) | F k] =ᵐ[P]
        fun ω => Real.exp (lam * (Y k ω - Y 0 ω)) *
          P[fun ω' => Real.exp (lam * (Y (k + 1) ω' - Y k ω')) | F k] ω :=
      condExp_mul_of_stronglyMeasurable_left hprev_meas hprod_int hstep_int
    have hih := ih (fun t ht => hY_meas t (by omega))
      (fun t ht => hY_int t (by omega))
      (fun t ht1 ht2 => hY_sup t ht1 (by omega))
      (fun t ht1 ht2 => hY_bdd t ht1 (by omega))
    calc ∫ ω, Real.exp (lam * (Y (k + 1) ω - Y 0 ω)) ∂P
        = ∫ ω, Real.exp (lam * (Y k ω - Y 0 ω)) * Real.exp (lam * (Y (k + 1) ω - Y k ω)) ∂P := by
            congr 1; ext ω; rw [← Real.exp_add]; congr 1; ring
      _ = ∫ ω, P[fun ω' => Real.exp (lam * (Y k ω' - Y 0 ω')) *
            Real.exp (lam * (Y (k + 1) ω' - Y k ω')) | F k] ω ∂P := (integral_condExp (F.le k)).symm
      _ = ∫ ω, Real.exp (lam * (Y k ω - Y 0 ω)) *
            P[fun ω' => Real.exp (lam * (Y (k + 1) ω' - Y k ω')) | F k] ω ∂P := integral_congr_ae hpull
      _ ≤ ∫ ω, Real.exp (lam * (Y k ω - Y 0 ω)) *
            Real.exp (lam ^ 2 * (c (k + 1)) ^ 2 / 2) ∂P := by
            apply integral_mono_ae
            · exact integrable_condExp.congr hpull
            · exact hprev_int.mul_const _
            · filter_upwards [hstep_cond] with ω hω
              exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
      _ = (∫ ω, Real.exp (lam * (Y k ω - Y 0 ω)) ∂P) *
            Real.exp (lam ^ 2 * (c (k + 1)) ^ 2 / 2) := integral_mul_const _ _
      _ ≤ Real.exp (lam ^ 2 * (∑ t ∈ Finset.Icc 1 k, (c t) ^ 2) / 2) *
            Real.exp (lam ^ 2 * (c (k + 1)) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * (∑ t ∈ Finset.Icc 1 (k + 1), (c t) ^ 2) / 2) := by
            rw [← Real.exp_add, Finset.sum_Icc_succ_top (by omega)]; congr 1; ring

theorem prove_claim_8 : claim_8 := by
  intro Ω _ P _ F Y c T a hY_meas hY_int hY_sup hY_bdd ha
  set V : ℝ := ∑ t ∈ Finset.Icc 1 T, (c t) ^ 2
  have hV_nonneg : 0 ≤ V := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hV : V = 0
  · rw [hV]; simp only [mul_zero, div_zero, neg_zero, Real.exp_zero]
    exact le_trans (measureReal_mono (Set.subset_univ _)) (by simp [Measure.real])
  · have hVpos : 0 < V := lt_of_le_of_ne hV_nonneg (Ne.symm hV)
    set lam : ℝ := a / V
    have hlam : 0 ≤ lam := div_nonneg ha hVpos.le
    have hdiff_bdd : ∀ ω, |Y T ω - Y 0 ω| ≤ ∑ t ∈ Finset.Icc 1 T, c t := by
      intro ω
      have htel : Y T ω - Y 0 ω = ∑ t ∈ Finset.Icc 1 T, (Y t ω - Y (t - 1) ω) := by
        clear hY_meas hY_int hY_sup hV hVpos hV_nonneg lam hlam
        induction T with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_Icc_succ_top (by omega)]
          have hprev := ihm (fun t ht1 ht2 => hY_bdd t ht1 (by omega))
          simp only [Nat.add_sub_cancel]; linarith
      rw [htel]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun t ht => hY_bdd t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 ω))
    have hexp_int : Integrable (fun ω => Real.exp (lam * (Y T ω - Y 0 ω))) P := by
      apply (integrable_const (Real.exp (lam * ∑ t ∈ Finset.Icc 1 T, c t))).mono'
      · exact (Real.continuous_exp.comp_stronglyMeasurable
          (((hY_meas T le_rfl).sub ((hY_meas 0 (Nat.zero_le T)).mono (F.mono (Nat.zero_le T)))).const_mul lam |>.mono (F.le T))).aestronglyMeasurable
      · filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (by nlinarith [le_of_abs_le (hdiff_bdd ω)])
    have hmarkov : Real.exp (lam * a) * P.real {ω | Y T ω - Y 0 ω ≥ a} ≤
        ∫ ω, Real.exp (lam * (Y T ω - Y 0 ω)) ∂P := by
      have hset : {ω | Y T ω - Y 0 ω ≥ a} ⊆
          {ω | Real.exp (lam * a) ≤ Real.exp (lam * (Y T ω - Y 0 ω))} :=
        fun ω hω => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hlam)
      calc Real.exp (lam * a) * P.real {ω | Y T ω - Y 0 ω ≥ a}
          ≤ Real.exp (lam * a) *
              P.real {ω | Real.exp (lam * a) ≤ Real.exp (lam * (Y T ω - Y 0 ω))} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hset) (Real.exp_pos _).le
        _ ≤ ∫ ω, Real.exp (lam * (Y T ω - Y 0 ω)) ∂P :=
              mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))
                hexp_int (Real.exp (lam * a))
    have hmgf := azuma_exp_integral_le P F Y c T lam hlam hY_meas hY_int hY_sup hY_bdd
    have hcomb := le_trans hmarkov hmgf
    have hdiv := (le_div_iff₀' (Real.exp_pos (lam * a))).mpr hcomb
    calc P.real {ω | Y T ω - Y 0 ω ≥ a}
        ≤ Real.exp (lam ^ 2 * V / 2) / Real.exp (lam * a) := hdiv
      _ = Real.exp (lam ^ 2 * V / 2 - lam * a) := (Real.exp_sub _ _).symm
      _ = Real.exp (-(a ^ 2) / (2 * V)) := by
            congr 1; simp only [lam]; field_simp [hVpos.ne']; ring

-- ============================================================
-- Part 3: Matrix / Auer counterexample (refutes claim_10)
-- ============================================================

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 50]
  let x : Fin 2 → ℝ := ![50, 50]
  have hA : A.IsHermitian := by
    rw [Matrix.IsHermitian]; ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hroot : ∀ j : Fin 2, hA.eigenvalues j = 1 ∨ hA.eigenvalues j = 50 := by
    intro j
    have hr := hA.charpoly_eq
    have hcp : A.charpoly = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 50) := by
      simp [A, Matrix.charpoly_diagonal, Fin.prod_univ_two]
    have hrt : (A.charpoly).eval (hA.eigenvalues j) = 0 := by
      rw [hr, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    rw [hcp] at hrt
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      mul_eq_zero, sub_eq_zero] at hrt
    exact hrt
  have hA_ge1 : ∀ j : Fin 2, 1 ≤ hA.eigenvalues j := by
    intro j; rcases hroot j with hj | hj <;> linarith
  rcases h 2 (by norm_num) A x hA hA_ge1 with ⟨lam, lam', e, e', hlam, hlam', hle, hbound⟩
  let hA' := hA.add (isHermitian_vecMulVec_self' x)
  let A' := A + Matrix.vecMulVec x x
  have htr : lam' 0 + lam' 1 = 5051 := by
    have h1 : ∑ j : Fin 2, hA'.eigenvalues j = Matrix.trace A' :=
      (hA'.trace_eq_sum_eigenvalues).symm
    have h2 : ∑ j : Fin 2, lam' j = ∑ j : Fin 2, hA'.eigenvalues j := by
      rw [hlam' 0 |> fun _ => Finset.sum_congr rfl fun j _ => hlam' j]
      exact Equiv.sum_comp e' hA'.eigenvalues
    have h3 : Matrix.trace A' = 5051 := by
      simp [A', A, x, Matrix.trace_fin_two, Matrix.vecMulVec_apply]
      norm_num
    rw [Fin.sum_univ_two] at h2; linarith
  have hdet : lam' 0 * lam' 1 = 127550 := by
    have h1 : ∏ j : Fin 2, hA'.eigenvalues j = A'.det :=
      (hA'.det_eq_prod_eigenvalues).symm
    have h2 : ∏ j : Fin 2, lam' j = ∏ j : Fin 2, hA'.eigenvalues j := by
      rw [Finset.prod_congr rfl fun j _ => hlam' j]
      exact Equiv.prod_comp e' hA'.eigenvalues
    have h3 : A'.det = 127550 := by
      simp [A', A, x, Matrix.det_fin_two, Matrix.vecMulVec_apply]
      norm_num
    rw [Fin.prod_univ_two] at h2; linarith
  have hAinv : A⁻¹ = Matrix.diagonal ![1, (50 : ℝ)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.diagonal_mul_diagonal]
  have hlhs : dotProduct x (A⁻¹.mulVec x) = 2550 := by
    rw [hAinv]
    simp [x, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
    norm_num
  have hlam_sum : lam 0 + lam 1 = 51 := by
    have h1 : ∑ j : Fin 2, hA.eigenvalues j = Matrix.trace A :=
      (hA.trace_eq_sum_eigenvalues).symm
    have h2 : ∑ j : Fin 2, lam j = ∑ j : Fin 2, hA.eigenvalues j := by
      rw [Finset.sum_congr rfl fun j _ => hlam j]
      exact Equiv.sum_comp e hA.eigenvalues
    have h3 : Matrix.trace A = 51 := by simp [A, Matrix.trace_fin_two]; norm_num
    rw [Fin.sum_univ_two] at h2; linarith
  have hlam_cases : (lam 0 = 1 ∧ lam 1 = 50) ∨ (lam 0 = 50 ∧ lam 1 = 1) := by
    rcases hroot (e 0) with h0 | h0 <;> rcases hroot (e 1) with h1 | h1
    · exfalso; linarith [hlam 0, hlam 1]
    · left; exact ⟨by linarith [hlam 0], by linarith [hlam 1]⟩
    · right; exact ⟨by linarith [hlam 0], by linarith [hlam 1]⟩
    · exfalso; linarith [hlam 0, hlam 1]
  have hroots_bound : ∀ u v : ℝ, u + v = 5051 → u * v = 127550 →
      (u < 26 ∧ 5025 < v) ∨ (v < 26 ∧ 5025 < u) := by
    intro u v hs hp
    have hq : u ^ 2 - 5051 * u + 127550 = 0 := by nlinarith
    have hu : (u - 26) * (u - 5025) > 0 := by linarith
    have hpos : (26 : ℝ) < 5025 := by norm_num
    rcases lt_or_ge u 26 with h1 | h1
    · left; exact ⟨h1, by linarith⟩
    · right
      have h2 : 5025 < u := by nlinarith
      exact ⟨by linarith, h2⟩
  rw [hlhs, Fin.sum_univ_two] at hbound
  have hle0 := hle 0; have hle1 := hle 1
  rcases hlam_cases with ⟨hl0, hl1⟩ | ⟨hl0, hl1⟩
  · rw [hl0] at hbound hle0; rw [hl1] at hbound hle1
    rcases hroots_bound (lam' 0) (lam' 1) htr hdet with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · linarith [show lam' 1 < 5026 by nlinarith]
    · linarith
  · rw [hl0] at hbound hle0; rw [hl1] at hbound hle1
    rcases hroots_bound (lam' 0) (lam' 1) htr hdet with ⟨h0, h1⟩ | ⟨h1, h0⟩
    · linarith
    · linarith [show lam' 0 < 5026 by nlinarith]

-- ============================================================
-- Part 4: Rademacher counterexample (refutes claim_9)
-- ============================================================

private lemma rademacher_mgf_le (lam : ℝ) :
    ((1 / 2 : ℝ) * Real.exp lam + (1 / 2 : ℝ) * Real.exp (-lam)) ≤ Real.exp (lam ^ 2 / 2) := by
  have : (1 / 2 : ℝ) * Real.exp lam + (1 / 2 : ℝ) * Real.exp (-lam) = Real.cosh lam := by
    rw [Real.cosh_eq]; ring
  rw [this]; exact Real.cosh_le_exp_half_sq lam

private noncomputable def unifBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbUnifBool : IsProbabilityMeasure unifBool where
  measure_univ := by
    simp only [unifBool, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
    rw [show (1 / 2 : ℝ≥0∞) + 1 / 2 = (1 + 1) / 2 by rw [ENNReal.add_div],
      show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma unifBool_integral (f : Bool → ℝ) :
    ∫ b, f b ∂unifBool = (f true + f false) / 2 := by
  rw [unifBool, integral_add_measure (integrable_dirac (by simp) |>.smul_measure (by simp))
    (integrable_dirac (by simp) |>.smul_measure (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

private lemma unifBool_prod_condSubGaussian (t : ℕ) (ht : 1 ≤ t) (R : ℝ) (hR : 0 ≤ R) :
    let Ω := ℕ → Bool
    let P : Measure Ω := Measure.infinitePi (fun _ : ℕ => unifBool)
    let F : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      { seq := fun k => ⨆ i ∈ Finset.Icc 1 k, MeasurableSpace.comap (fun ω : Ω => ω i) inferInstance
        mono' := fun i j hij => iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.Icc_subset_Icc_right hij hi) le_rfl
        le' := fun k => iSup₂_le fun i _ => Measurable.comap_le (measurable_pi_apply i) }
    condSubGaussian P (F (t - 1))
      (fun ω => if ω t then R else -R) R := by
  intro Ω P F
  let f : Ω → ℝ := fun ω => if ω t then R else -R
  have hf_meas : Measurable f := by
    change Measurable (fun ω : Ω => (fun b : Bool => if b then R else -R) (ω t))
    exact (Measurable.of_discrete (f := fun b : Bool => if b then R else -R)).comp (measurable_pi_apply t)
  have hf_indep : Indep (MeasurableSpace.comap f inferInstance) (F (t - 1)) P := by
    have hcoord : Indep (MeasurableSpace.comap (fun ω : Ω => ω t) inferInstance) (F (t - 1)) P := by
      have hi := iIndepFun_infinitePi (P := fun _ : ℕ => unifBool)
        (X := fun _ (b : Bool) => b) (fun _ => measurable_id)
      have hdisj : Disjoint ({t} : Set ℕ) (Finset.Icc 1 (t - 1) : Set ℕ) := by
        rw [Set.disjoint_singleton_left, Finset.mem_coe, Finset.mem_Icc]; omega
      have hsub := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi.iIndep hdisj
      simpa only [iSup_singleton, Finset.mem_coe] using hsub
    refine indep_of_indep_of_le_left hcoord ?_
    rintro s ⟨u, hu, rfl⟩
    exact ⟨(fun b : Bool => if b then R else -R) ⁻¹' u, Measurable.of_discrete hu, rfl⟩
  have hf_law : P.map f = unifBool.map (fun b : Bool => if b then R else -R) := by
    have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => unifBool) t
    calc P.map f = (P.map (fun ω : Ω => ω t)).map (fun b : Bool => if b then R else -R) :=
          (Measure.map_map (g := fun b : Bool => if b then R else -R) Measurable.of_discrete (measurable_pi_apply t)).symm
      _ = unifBool.map (fun b : Bool => if b then R else -R) := by rw [hp.map_eq]
  have hf_int : Integrable f P := by
    apply (integrable_const R).mono' hf_meas.aestronglyMeasurable
    filter_upwards with ω; by_cases h : ω t <;> simp [f, h, abs_of_nonneg hR]
  have hexp_int : ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * f ω)) P := by
    intro lam
    apply (integrable_const (Real.exp (|lam| * R))).mono'
      ((hf_meas.const_mul lam).exp.aestronglyMeasurable)
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have : |f ω| = R := by by_cases h : ω t <;> simp [f, h, abs_of_nonneg hR]
    calc lam * f ω ≤ |lam * f ω| := le_abs_self _
      _ = |lam| * |f ω| := abs_mul _ _
      _ = |lam| * R := by rw [this]
  refine ⟨hf_int, ?_, fun lam => ⟨hexp_int lam, ?_⟩⟩
  · have hce : P[f | F (t - 1)] =ᵐ[P] fun _ => ∫ ω, f ω ∂P :=
      condExp_indep_eq (Measurable.comap_le hf_meas) (F.le (t - 1))
        (comap_measurable f).stronglyMeasurable hf_indep
    have hmean : ∫ ω, f ω ∂P = 0 := by
      have : ∫ ω, f ω ∂P = ∫ y, y ∂(P.map f) := (integral_map hf_meas.aemeasurable measurable_id.aestronglyMeasurable).symm
      rw [this, hf_law, integral_map (φ := fun b : Bool => if b then R else -R) (f := fun y : ℝ => y)
        Measurable.of_discrete.aemeasurable measurable_id.aestronglyMeasurable, unifBool_integral]
      simp
    filter_upwards [hce] with ω hω
    change P[f | F (t - 1)] ω = 0
    rw [hω, hmean]
  · have hgl_meas : Measurable (fun ω => Real.exp (lam * f ω)) := (hf_meas.const_mul lam).exp
    have hgl_indep : Indep (MeasurableSpace.comap (fun ω => Real.exp (lam * f ω)) inferInstance)
        (F (t - 1)) P := by
      refine indep_of_indep_of_le_left hf_indep ?_
      rintro s ⟨u, hu, rfl⟩
      exact ⟨(fun y : ℝ => Real.exp (lam * y)) ⁻¹' u, (measurable_const.mul measurable_id).exp hu, rfl⟩
    have hce := condExp_indep_eq (Measurable.comap_le hgl_meas) (F.le (t - 1))
      (comap_measurable (fun ω => Real.exp (lam * f ω))).stronglyMeasurable hgl_indep
    have hmean : ∫ ω, Real.exp (lam * f ω) ∂P ≤ Real.exp (lam ^ 2 * R ^ 2 / 2) := by
      have h1 : ∫ ω, Real.exp (lam * f ω) ∂P = ∫ y, Real.exp (lam * y) ∂(P.map f) :=
        (integral_map hf_meas.aemeasurable (measurable_const.mul measurable_id).exp.aestronglyMeasurable).symm
      rw [h1, hf_law,
        integral_map (φ := fun b : Bool => if b then R else -R) (f := fun y : ℝ => Real.exp (lam * y))
          Measurable.of_discrete.aemeasurable
          (measurable_const.mul measurable_id).exp.aestronglyMeasurable,
        unifBool_integral]
      have hstep := rademacher_mgf_le (lam * R)
      simp only [ite_true, show (false = true) = False by decide, ite_false]
      have hl : (Real.exp (lam * R) + Real.exp (lam * -R)) / 2 =
          (1 / 2 : ℝ) * Real.exp (lam * R) + (1 / 2 : ℝ) * Real.exp (-(lam * R)) := by ring
      rw [hl]
      convert hstep using 2; ring
    filter_upwards [hce] with ω hω
    linarith

private lemma unifBool_infPi_cyl_card {n : ℕ} (S : Finset (Fin n → Bool)) :
    let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ => unifBool)
    P.real {ω | (fun i : Fin n => ω (i.val + 1)) ∈ S} = (S.card : ℝ) / (2 : ℝ) ^ n := by
  intro P
  let e : (ℕ → Bool) → (Fin n → Bool) := fun ω i => ω (i.val + 1)
  have he_meas : Measurable e := Measurable.of_eval (fun i => measurable_pi_apply (i.val + 1))
  have hlaw : P.map e = Measure.pi (fun _ : Fin n => unifBool) :=
    infinitePi_map_fin_shift unifBool n
  have hsingle : ∀ v : Fin n → Bool, (Measure.pi (fun _ : Fin n => unifBool)) {v} =
      ((1 / 2 : ℝ≥0∞) ^ n) := by
    intro v
    have hset : ({v} : Set (Fin n → Bool)) = Set.univ.pi (fun i => {v i}) := by
      ext w; simp [funext_iff]
    rw [hset, Measure.pi_pi]
    have : ∀ i : Fin n, unifBool {v i} = 1 / 2 := by
      intro i; cases v i <;> simp [unifBool]
    simp [this]
  rw [Measure.real]
  have hpre : {ω | e ω ∈ S} = e ⁻¹' (S : Set (Fin n → Bool)) := rfl
  rw [hpre, ← Measure.map_apply he_meas (MeasurableSet.of_discrete), hlaw]
  have hunion : (S : Set (Fin n → Bool)) = ⋃ v ∈ S, {v} := by ext w; simp
  rw [hunion, measure_biUnion_finset (fun a _ b _ hab => Set.disjoint_singleton.mpr hab)
    (fun _ _ => MeasurableSet.of_discrete)]
  simp only [hsingle, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  simp [div_eq_mul_inv, inv_pow]

theorem refute_claim_9 : ¬ claim_9 := by
  intro h
  let Ω := ℕ → Bool
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ => unifBool)
  let F' : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k => ⨆ i ∈ Finset.Icc 1 k, MeasurableSpace.comap (fun ω : Ω => ω i) inferInstance
      mono' := fun i j hij => iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.Icc_subset_Icc_right hij hi) le_rfl
      le' := fun k => iSup₂_le fun i _ => Measurable.comap_le (measurable_pi_apply i) }
  let mVec : ℕ → Ω → Fin 1 → ℝ := fun _ _ _ => 1
  let η : ℕ → Ω → ℝ := fun t ω => if ω t then 1 else -1
  have hres := h 1 le_rfl Ω P F' mVec η 1 (by norm_num)
    (fun _ _ => measurable_const)
    (fun t ht => by
      have hm : Measurable[F' t] (fun ω : Ω => ω t) :=
        Measurable.mono (comap_measurable (fun ω : Ω => ω t)) (by
          apply le_iSup₂_of_le t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
          exact le_rfl) le_rfl
      exact (Measurable.of_discrete (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp hm)
    (fun t ht => unifBool_prod_condSubGaussian t ht 1 (by norm_num))
    (1 / 1000) (by norm_num) 18
  simp only at hres
  have hlog : Real.log (((18 : ℝ) + 1) / (1 / 1000)) < 196 / 19 := by
    have : ((18 : ℝ) + 1) / (1 / 1000) = 19000 := by norm_num
    rw [this]
    -- Show 19000 < exp (196 / 19), using exp 1 > 2.718
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2.71 : ℝ) < Real.exp 1 := by
      have h1 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
      norm_num at h1; linarith
    have he10 : (2.71 : ℝ) ^ 10 < Real.exp 10 := by
      calc (2.71 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
    have hpow : (19000 : ℝ) < (2.71 : ℝ) ^ 10 := by norm_num
    calc (19000 : ℝ) < Real.exp 10 := lt_trans hpow he10
      _ ≤ Real.exp (196 / 19) := Real.exp_le_exp.mpr (by norm_num)
  let bad : Finset (Fin 18 → Bool) :=
    Finset.univ.filter (fun v : Fin 18 → Bool =>
      14 ≤ |(Finset.univ.sum (fun i : Fin 18 => if v i then (1 : ℤ) else -1))|)
  have hbad_card : 344 ≤ bad.card := by
    have hsub :
        (Finset.univ.filter (fun v : Fin 18 → Bool =>
          (Finset.univ.filter (fun i => v i = true)).card ≤ 2 ∨
          16 ≤ (Finset.univ.filter (fun i => v i = true)).card)).card ≤ bad.card := by
      apply Finset.card_le_card
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hsum : (∑ i : Fin 18, if v i then (1 : ℤ) else -1) =
          2 * ((Finset.univ.filter (fun i => v i = true)).card : ℤ) - 18 := by
        have h1 : ∀ i : Fin 18, (if v i then (1 : ℤ) else -1) =
            (if v i = true then (2 : ℤ) else 0) - 1 := by
          intro i; cases v i <;> simp
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
        simp [mul_comm]
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsum]
      rw [le_abs]
      rcases hv with hlo | hhi
      · right; omega
      · left; omega
    have hcard_eq : (Finset.univ.filter (fun v : Fin 18 → Bool =>
          (Finset.univ.filter (fun i => v i = true)).card ≤ 2 ∨
          16 ≤ (Finset.univ.filter (fun i => v i = true)).card)).card = 344 := by
      -- Count subsets of Fin 18 of size 0, 1, 2, 16, 17, 18 via powersetCard
      let f : (Fin 18 → Bool) → Finset (Fin 18) := fun v => Finset.univ.filter (fun i => v i = true)
      have hbij : (Finset.univ.filter (fun v : Fin 18 → Bool =>
          (f v).card ≤ 2 ∨ 16 ≤ (f v).card)).card =
          (Finset.univ.filter (fun s : Finset (Fin 18) => s.card ≤ 2 ∨ 16 ≤ s.card)).card := by
        apply Finset.card_bij (fun v _ => f v)
        · intro v hv; simpa using hv
        · intro v1 _ v2 _ heq; ext i
          have := Finset.ext_iff.mp heq i
          simp only [f, Finset.mem_filter, Finset.mem_univ, true_and] at this
          cases h1 : v1 i <;> cases h2 : v2 i <;> simp_all
        · intro s hs
          refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
          · have hfs : f (fun i => decide (i ∈ s)) = s := by ext i; simp [f]
            simpa [hfs] using hs
          · ext i; simp [f]
      rw [hbij]
      have hdecomp : Finset.univ.filter (fun s : Finset (Fin 18) => s.card ≤ 2 ∨ 16 ≤ s.card) =
          (Finset.univ : Finset (Fin 18)).powersetCard 0 ∪
          (Finset.univ : Finset (Fin 18)).powersetCard 1 ∪
          (Finset.univ : Finset (Fin 18)).powersetCard 2 ∪
          (Finset.univ : Finset (Fin 18)).powersetCard 16 ∪
          (Finset.univ : Finset (Fin 18)).powersetCard 17 ∪
          (Finset.univ : Finset (Fin 18)).powersetCard 18 := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_powersetCard, Finset.subset_univ]
        have hle : s.card ≤ 18 := by simpa using Finset.card_le_univ s
        omega
      rw [hdecomp]
      repeat rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro s hs1 hs2
        simp only [Finset.mem_union, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs1 hs2
        omega)]
      simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      rw [show Nat.choose 18 16 = Nat.choose 18 2 from Nat.choose_symm (by norm_num : 2 ≤ 18),
        show Nat.choose 18 17 = Nat.choose 18 1 from Nat.choose_symm (by norm_num : 1 ≤ 18),
        Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_two_right]
    omega
  let goodE : Set Ω := {ω | symNorm
    ((1 : Matrix (Fin 1) (Fin 1) ℝ) +
      ∑ τ ∈ Finset.Icc 1 18, Matrix.vecMulVec (mVec τ ω) (mVec τ ω))⁻¹
    (∑ τ ∈ Finset.Icc 1 18, (η τ ω) • mVec τ ω) ≤
    1 * Real.sqrt ((1 : ℝ) * Real.log (((18 : ℝ) + 1) / (1 / 1000)))}
  let badE : Set Ω := {ω | (fun i : Fin 18 => ω (i.val + 1)) ∈ bad}
  have hdisj : Disjoint goodE badE := by
    rw [Set.disjoint_left]
    intro ω hgood hbad
    simp only [badE, Set.mem_setOf_eq, bad, Finset.mem_filter, Finset.mem_univ, true_and] at hbad
    simp only [goodE, Set.mem_setOf_eq] at hgood
    have hM : (1 : Matrix (Fin 1) (Fin 1) ℝ) +
        ∑ τ ∈ Finset.Icc 1 18, Matrix.vecMulVec (mVec τ ω) (mVec τ ω) =
        Matrix.diagonal (fun _ : Fin 1 => (19 : ℝ)) := by
      ext i j; fin_cases i; fin_cases j
      simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply, mVec,
        Matrix.vecMulVec_apply, mul_one, Matrix.diagonal_apply_eq]
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      norm_num
    have hMinv : (Matrix.diagonal (fun _ : Fin 1 => (19 : ℝ)))⁻¹ =
        Matrix.diagonal (fun _ : Fin 1 => (19 : ℝ)⁻¹) := by
      apply Matrix.inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
      simp [Matrix.diagonal_mul_diagonal]
    have hxi : (∑ τ ∈ Finset.Icc 1 18, (η τ ω) • mVec τ ω) 0 =
        ((∑ i : Fin 18, if ω (i.val + 1) then (1 : ℤ) else -1) : ℝ) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mVec, mul_one]
      have hbij : ∑ τ ∈ Finset.Icc 1 18, η τ ω = ∑ i : Fin 18, η (i.val + 1) ω := by
        refine (Finset.sum_bij (fun (i : Fin 18) _ => i.val + 1) ?_ ?_ ?_ ?_).symm
        · intro i _; rw [Finset.mem_Icc]; omega
        · intro a _ b _ hab; ext; omega
        · intro τ hτ; rw [Finset.mem_Icc] at hτ
          exact ⟨⟨τ - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hτ.1⟩
        · intro i _; rfl
      rw [hbij]; push_cast
      apply Finset.sum_congr rfl; intro i _; by_cases h : ω (i.val + 1) <;> simp [η, h]
    rw [hM, hMinv] at hgood
    have hsn : symNorm (Matrix.diagonal (fun _ : Fin 1 => (19 : ℝ)⁻¹))
        (∑ τ ∈ Finset.Icc 1 18, (η τ ω) • mVec τ ω) =
        |(∑ i : Fin 18, if ω (i.val + 1) then (1 : ℤ) else -1 : ℝ)| / Real.sqrt 19 := by
      unfold symNorm symQuadForm
      simp only [dotProduct, Fin.sum_univ_one, Matrix.mulVec_diagonal, hxi]
      have : ((∑ i : Fin 18, if ω (i.val + 1) then (1 : ℤ) else -1) : ℝ) *
          (19⁻¹ * ((∑ i : Fin 18, if ω (i.val + 1) then (1 : ℤ) else -1) : ℝ)) =
          (((∑ i : Fin 18, if ω (i.val + 1) then (1 : ℤ) else -1) : ℝ) / Real.sqrt 19) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [this, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    rw [hsn, one_mul, one_mul] at hgood
    have h14 : (14 : ℝ) ≤ |((∑ i : Fin 18, if ω (i.val + 1) then (1 : ℤ) else -1) : ℝ)| := by
      exact_mod_cast hbad
    have h14_div : 14 / Real.sqrt 19 ≤
        Real.sqrt (Real.log (((18 : ℝ) + 1) / (1 / 1000))) :=
      le_trans (div_le_div_of_nonneg_right h14 (Real.sqrt_pos.mpr (by norm_num)).le) hgood
    have hsq := pow_le_pow_left₀ (by positivity) h14_div 2
    rw [div_pow, Real.sq_sqrt (by norm_num),
      Real.sq_sqrt (Real.log_nonneg (by norm_num))] at hsq
    norm_num at hsq
    linarith
  have hbad_meas : MeasurableSet badE :=
    (Measurable.of_eval (fun i : Fin 18 => measurable_pi_apply (i.val + 1)))
      MeasurableSet.of_discrete
  have hbad_prob : P.real badE = (bad.card : ℝ) / (2 : ℝ) ^ 18 := unifBool_infPi_cyl_card bad
  have hsum_le : P.real goodE + P.real badE ≤ 1 := by
    rw [← measureReal_union hdisj hbad_meas]; exact measureReal_le_one
  have hbad_ge : (344 : ℝ) / (2 : ℝ) ^ 18 ≤ P.real badE := by
    rw [hbad_prob]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hbad_card) (by positivity)
  have hnum : (1 / 1000 : ℝ) < (344 : ℝ) / (2 : ℝ) ^ 18 := by norm_num
  have hgood_ge : 1 - (1 / 1000 : ℝ) ≤ P.real goodE := hres
  linarith

-- ============================================================
-- Part 5: Gaussian linear combinations & chi-square tail bound
-- ============================================================

private lemma stdGaussVec_map_dotProduct {d : ℕ} (w : Fin d → ℝ)
    (hw : dotProduct w w = 1) :
    (stdGaussVec d).map (fun x => dotProduct w x) = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  have hmeas : Measurable (fun x : Fin d → ℝ => dotProduct w x) := by
    unfold dotProduct
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
  have hcexp_c : Continuous (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) :=
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
  have hstep1 : ∫ y : ℝ, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂((stdGaussVec d).map (fun x => dotProduct w x)) =
      ∫ x : Fin d → ℝ, ∏ i : Fin d, Complex.exp (((t * w i : ℝ) : ℂ) * (x i : ℂ) * Complex.I) ∂(stdGaussVec d) := by
    rw [integral_map hmeas.aemeasurable hcexp_c.aestronglyMeasurable]
    congr 1; ext x
    have : (t : ℂ) * ((dotProduct w x : ℝ) : ℂ) * Complex.I =
        ∑ i : Fin d, ((t * w i : ℝ) : ℂ) * (x i : ℂ) * Complex.I := by
      simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [this, Complex.exp_sum]
  rw [charFun_apply_real, charFun_gaussianReal, hstep1]
  have hind : iIndepFun (fun i (x : Fin d → ℝ) => x i) (stdGaussVec d) :=
    iIndepFun_pi (μ := fun _ : Fin d => gaussianReal 0 1) (fun _ => aemeasurable_id)
  have hprod := hind.integral_fun_prod_comp (fun i => (measurable_pi_apply i).aemeasurable)
    (f := fun i (y : ℝ) => Complex.exp (((t * w i : ℝ) : ℂ) * (y : ℂ) * Complex.I))
    (fun i => (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp).aestronglyMeasurable)
  rw [hprod]
  have heach : ∀ i : Fin d,
      ∫ x, Complex.exp (((t * w i : ℝ) : ℂ) * (x i : ℂ) * Complex.I) ∂(stdGaussVec d) =
      Complex.exp (-(((t * w i : ℝ) : ℂ)) ^ 2 / 2) := by
    intro i
    have hmap : (stdGaussVec d).map (fun x => x i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).map_eq
    have hi : ∫ x, Complex.exp (((t * w i : ℝ) : ℂ) * (x i : ℂ) * Complex.I) ∂(stdGaussVec d) =
        ∫ y, Complex.exp (((t * w i : ℝ) : ℂ) * (y : ℂ) * Complex.I) ∂(gaussianReal 0 1) := by
      rw [← hmap, integral_map (measurable_pi_apply i).aemeasurable
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp).aestronglyMeasurable]
    have hcf : ∫ y, Complex.exp (((t * w i : ℝ) : ℂ) * (y : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
        charFun (gaussianReal 0 1) (t * w i) := by
      rw [charFun_apply_real]
    rw [hi, hcf, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, mul_one]
    congr 1; ring
  simp_rw [heach, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, NNReal.coe_one, Complex.ofReal_one, mul_one]
  have hsum : ∑ i : Fin d, -(↑(t * w i) : ℂ) ^ 2 / 2 = -(t : ℂ) ^ 2 * (∑ i : Fin d, (w i : ℂ) ^ 2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _; push_cast; ring
  rw [hsum]
  have hwC : ∑ i : Fin d, (w i : ℂ) ^ 2 = 1 := by
    have : ∑ i : Fin d, w i ^ 2 = 1 := by
      simpa [dotProduct, pow_two] using hw
    exact_mod_cast this
  rw [hwC]; ring

private lemma gaussian_exp_sq_integral {s : ℝ} (hs : s < 1 / 2) :
    ∫ x, Real.exp (s * x ^ 2) ∂(gaussianReal 0 1) = (Real.sqrt (1 - 2 * s))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul, stdGauss_pdf_eq]
  have hb : 0 < (1 - 2 * s) / 2 := by linarith
  have hrew : (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) *
      Real.exp (s * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * s) / 2) * x ^ 2) := by
    ext x; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian ((1 - 2 * s) / 2)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / ((1 - 2 * s) / 2) = (2 * Real.pi) / (1 - 2 * s) := by field_simp
  rw [h1, Real.sqrt_div (by positivity)]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

private lemma gaussian_exp_sq_integrable {s : ℝ} (hs : s < 1 / 2) :
    Integrable (fun x : ℝ => Real.exp (s * x ^ 2)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall (fun x => by simp [gaussianPDF]))]
  have hb : 0 < (1 - 2 * s) / 2 := by linarith
  have hi : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-((1 - 2 * s) / 2) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  refine hi.congr (Filter.Eventually.of_forall (fun x => ?_))
  simp only [gaussianPDF, stdGauss_pdf_eq]
  rw [ENNReal.toReal_ofReal (by positivity), mul_comm (Real.exp (s * x ^ 2)), mul_assoc, ← Real.exp_add]
  congr 2; ring

-- ============================================================
-- Part 6: Conditional expectation via independence (Fubini)
-- ============================================================

private lemma condExp_indep_eval {Ω α β : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (mBox : {m' : MeasurableSpace Ω // m' ≤ mΩ})
    {X : Ω → α} {Y : Ω → β} (hX : Measurable[mBox.1] X) (hY : Measurable Y)
    (hXY : Indep (MeasurableSpace.comap Y inferInstance) mBox.1 P)
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f))
    (hf_int : Integrable (fun ω => f (X ω) (Y ω)) P) :
    P[fun ω => f (X ω) (Y ω) | mBox.1] =ᵐ[P] fun ω => ∫ y, f (X ω) y ∂(P.map Y) := by
  haveI : SigmaFinite (P.trim mBox.2) := (isFiniteMeasure_trim mBox.2).toSigmaFinite
  haveI : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hindF : IndepFun X Y P :=
    (indep_of_indep_of_le_right hXY (fun s hs => by
      rcases hs with ⟨u, hu, rfl⟩; exact hX hu)).symm
  have hprod_map : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX.mono mBox.2 le_rfl).aemeasurable hY.aemeasurable).mp hindF
  have hf_prod_int : Integrable (Function.uncurry f) ((P.map X).prod (P.map Y)) := by
    rw [← hprod_map]
    exact (integrable_map_measure hf.aestronglyMeasurable
      ((hX.mono mBox.2 le_rfl).prodMk hY).aemeasurable).mpr hf_int
  have hsm_g : StronglyMeasurable[mBox.1] (fun ω => ∫ y, f (X ω) y ∂(P.map Y)) := by
    have h1 : StronglyMeasurable (fun x : α => ∫ y, f x y ∂(P.map Y)) :=
      hf.stronglyMeasurable.integral_prod_right
    exact h1.comp_measurable hX
  have hint_g : Integrable (fun ω => ∫ y, f (X ω) y ∂(P.map Y)) P := by
    have h1 : Integrable (fun x : α => ∫ y, f x y ∂(P.map Y)) (P.map X) :=
      hf_prod_int.integral_prod_left
    exact (integrable_map_measure h1.aestronglyMeasurable (hX.mono mBox.2 le_rfl).aemeasurable).mp h1
  refine (ae_eq_condExp_of_forall_setIntegral_eq mBox.2 hf_int
    (fun s _ _ => hint_g.integrableOn) (fun s hs _ => ?_) hsm_g.aestronglyMeasurable).symm
  let X' : Ω → α × ℝ := fun ω => (X ω, s.indicator (fun _ => (1 : ℝ)) ω)
  have hX'_meas : Measurable[mBox.1] X' :=
    hX.prodMk (measurable_const.indicator hs)
  have hind' : IndepFun X' Y P :=
    (indep_of_indep_of_le_right hXY (fun u hu => by
      rcases hu with ⟨v, hv, rfl⟩; exact hX'_meas hv)).symm
  have hmap' : P.map (fun ω => (X' ω, Y ω)) = (P.map X').prod (P.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX'_meas.mono mBox.2 le_rfl).aemeasurable hY.aemeasurable).mp hind'
  let F : (α × ℝ) × β → ℝ := fun p => p.1.2 * f p.1.1 p.2
  have hF_meas : Measurable F :=
    (measurable_snd.comp measurable_fst).mul (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hlhs : ∫ ω in s, f (X ω) (Y ω) ∂P = ∫ ω, F (X' ω, Y ω) ∂P := by
    rw [← integral_indicator (mBox.2 s hs)]
    congr 1; ext ω; by_cases hω : ω ∈ s <;> simp [F, X', hω]
  have hrhs : ∫ ω in s, (∫ y, f (X ω) y ∂(P.map Y)) ∂P =
      ∫ q, (∫ y, F (q, y) ∂(P.map Y)) ∂(P.map X') := by
    rw [← integral_indicator (mBox.2 s hs),
      integral_map (hX'_meas.mono mBox.2 le_rfl).aemeasurable
        (hF_meas.stronglyMeasurable.integral_prod_right).aestronglyMeasurable]
    congr 1; ext ω
    by_cases hω : ω ∈ s <;> simp [F, X', hω]
  have hF_int : Integrable F ((P.map X').prod (P.map Y)) := by
    rw [← hmap']
    refine (integrable_map_measure hF_meas.aestronglyMeasurable
      ((hX'_meas.mono mBox.2 le_rfl).prodMk hY).aemeasurable).mpr ?_
    refine (hf_int.norm).mono' (hF_meas.comp ((hX'_meas.mono mBox.2 le_rfl).prodMk hY)).aestronglyMeasurable ?_
    filter_upwards with ω
    by_cases hω : ω ∈ s <;> simp [F, X', hω]
  rw [hlhs, hrhs, ← integral_map ((hX'_meas.mono mBox.2 le_rfl).prodMk hY).aemeasurable hF_meas.aestronglyMeasurable,
    hmap', integral_prod _ hF_int]

-- ============================================================
-- Part 7: Counterexample for claim_2 (Lemma 1, lem:E(t), d=1, R=1)
-- ============================================================

private lemma gaussian_sum_law (n : ℕ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map
      (fun ω : Fin n → ℝ => ∑ i : Fin n, ω i) = gaussianReal 0 (n : ℝ≥0) := by
  induction n with
  | zero => simp [Measure.map_const]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
    have hrew : (fun ω : Fin (k + 1) → ℝ => ∑ i : Fin (k + 1), ω i) =
        (fun p : ℝ × (Fin k → ℝ) => p.1 + ∑ i : Fin k, p.2 i) ∘ e := by
      ext ω; simp [e, Fin.sum_univ_succ, Fin.tail]
    rw [hrew, ← Measure.map_map (by fun_prop) e.measurable, hmp.map_eq]
    have hind : IndepFun (fun p : ℝ × (Fin k → ℝ) => p.1)
        (fun p : ℝ × (Fin k → ℝ) => ∑ i : Fin k, p.2 i)
        ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin k => gaussianReal 0 1))) :=
      indepFun_prod (μ := gaussianReal 0 1) (ν := Measure.pi (fun _ : Fin k => gaussianReal 0 1))
        measurable_id (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i))
    have hL1 : HasLaw (fun p : ℝ × (Fin k → ℝ) => p.1) (gaussianReal 0 1)
        ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin k => gaussianReal 0 1))) :=
      ⟨measurable_fst.aemeasurable, by
        rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hL2 : HasLaw (fun p : ℝ × (Fin k → ℝ) => ∑ i : Fin k, p.2 i)
        (gaussianReal 0 (k : ℝ≥0))
        ((gaussianReal 0 1).prod (Measure.pi (fun _ : Fin k => gaussianReal 0 1))) :=
      ⟨(Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_snd)).aemeasurable, by
        have hm_sum : Measurable (fun x : Fin k → ℝ => ∑ i : Fin k, x i) :=
          Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
        rw [show (fun p : ℝ × (Fin k → ℝ) => ∑ i : Fin k, p.2 i) =
            (fun x : Fin k → ℝ => ∑ i : Fin k, x i) ∘ Prod.snd from rfl,
          ← Measure.map_map hm_sum measurable_snd,
          Measure.map_snd_prod, measure_univ, one_smul, ih]⟩
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind hL1 hL2
    change Measure.map ((fun p : ℝ × (Fin k → ℝ) => p.1) + (fun p => ∑ i : Fin k, p.2 i)) _ = _
    rw [hadd]; simp [Nat.cast_add, add_comm]

theorem refute_claim_2 : ¬ claim_2 := by
  intro h
  obtain ⟨T, hT_eq⟩ : ∃ n : ℕ, n = 10 ^ 8 := ⟨10 ^ 8, rfl⟩
  obtain ⟨δ, hδ_eq⟩ : ∃ r : ℝ, r = 1 / (10 ^ 8 : ℝ) := ⟨1 / (10 ^ 8 : ℝ), rfl⟩
  let Ω := ℕ → ℝ × ℝ
  -- coord 1 = reward noise η_t ~ N(0,1), coord 2 = TS noise ζ_t ~ N(0,1)
  let μ0 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ => μ0)
  let F : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k => ⨆ i ∈ Finset.Icc 1 k, MeasurableSpace.comap (fun ω : Ω => ω i) inferInstance
      mono' := fun i j hij => iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.Icc_subset_Icc_right hij hi) le_rfl
      le' := fun k => iSup₂_le fun i _ => Measurable.comap_le (measurable_pi_apply i) }
  have hη_sg : ∀ t, 1 ≤ t → t ≤ T →
      condSubGaussian P (F (t - 1)) (fun ω : Ω => (ω t).1) 1 := by
    intro t ht _
    let f : Ω → ℝ := fun ω => (ω t).1
    have hf_meas : Measurable f := measurable_fst.comp (measurable_pi_apply t)
    have hf_indep : Indep (MeasurableSpace.comap f inferInstance) (F (t - 1)) P := by
      have hi := iIndepFun_infinitePi (P := fun _ : ℕ => μ0)
        (X := fun _ (p : ℝ × ℝ) => p) (fun _ => measurable_id)
      have hdisj : Disjoint ({t} : Set ℕ) (Finset.Icc 1 (t - 1) : Set ℕ) := by
        rw [Set.disjoint_singleton_left, Finset.mem_coe, Finset.mem_Icc]; omega
      have hsub := indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi.iIndep hdisj
      have hsub' : Indep (MeasurableSpace.comap (fun ω : Ω => ω t) inferInstance) (F (t - 1)) P := by
        simpa only [iSup_singleton, Finset.mem_coe] using hsub
      exact indep_of_indep_of_le_left hsub' (by
        rintro s ⟨u, hu, rfl⟩; exact ⟨Prod.fst ⁻¹' u, measurable_fst hu, rfl⟩)
    have hf_law : P.map f = gaussianReal 0 1 := by
      have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => μ0) t
      calc P.map f = (P.map (fun ω : Ω => ω t)).map Prod.fst :=
            (Measure.map_map measurable_fst (measurable_pi_apply t)).symm
        _ = μ0.map Prod.fst := by rw [hp.map_eq]
        _ = gaussianReal 0 1 := by simp [μ0, Measure.map_fst_prod]
    have hf_int : Integrable f P := by
      have h1 : Integrable id (P.map f) := by rw [hf_law]; exact (memLp_id_gaussianReal 1).integrable le_rfl
      exact (integrable_map_measure measurable_id.aestronglyMeasurable hf_meas.aemeasurable).mp h1
    have hexp_int : ∀ lam : ℝ, Integrable (fun ω => Real.exp (lam * f ω)) P := fun lam => by
      have h1 : Integrable (fun y : ℝ => Real.exp (lam * y)) (P.map f) := by
        rw [hf_law]; exact integrable_exp_mul_gaussianReal lam
      exact (integrable_map_measure
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        hf_meas.aemeasurable).mp h1
    refine ⟨hf_int, ?_, fun lam => ⟨hexp_int lam, ?_⟩⟩
    · have hce := condExp_indep_eq (Measurable.comap_le hf_meas) (F.le (t - 1))
        (comap_measurable f).stronglyMeasurable hf_indep
      have hmean : ∫ ω, f ω ∂P = 0 := by
        have h1 : ∫ ω, f ω ∂P = ∫ y : ℝ, y ∂(P.map f) :=
          (integral_map hf_meas.aemeasurable (measurable_id.aestronglyMeasurable)).symm
        rw [h1, hf_law, integral_id_gaussianReal]
      filter_upwards [hce] with ω hω
      change P[f | F (t - 1)] ω = 0
      rw [hω, hmean]
    · have hgl_meas : Measurable (fun ω => Real.exp (lam * f ω)) := (hf_meas.const_mul lam).exp
      have hgl_indep : Indep (MeasurableSpace.comap (fun ω => Real.exp (lam * f ω)) inferInstance)
          (F (t - 1)) P := indep_of_indep_of_le_left hf_indep (by
        rintro s ⟨u, hu, rfl⟩
        exact ⟨(fun y : ℝ => Real.exp (lam * y)) ⁻¹' u, (measurable_const.mul measurable_id).exp hu, rfl⟩)
      have hce := condExp_indep_eq (Measurable.comap_le hgl_meas) (F.le (t - 1))
        (comap_measurable (fun ω => Real.exp (lam * f ω))).stronglyMeasurable hgl_indep
      have hmgf : ∫ ω, Real.exp (lam * f ω) ∂P = Real.exp (lam ^ 2 / 2) := by
        have h1 : ∫ ω, Real.exp (lam * f ω) ∂P = ∫ y, Real.exp (lam * y) ∂(P.map f) :=
          (integral_map hf_meas.aemeasurable
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable).symm
        rw [h1, hf_law]
        have := congr_fun (mgf_id_gaussianReal (μ := 0) (v := 1)) lam
        simpa [mgf, pow_two] using this
      filter_upwards [hce] with ω hω
      change P[fun ω' => Real.exp (lam * f ω') | F (t - 1)] ω ≤ Real.exp (lam ^ 2 * 1 ^ 2 / 2)
      rw [hω, hmgf, one_pow, mul_one]
  let M : LinearContextualTS 1 1 T 1 δ Ω P :=
    { hd := one_pos
      hN := one_pos
      hR := by norm_num
      hδ0 := by rw [hδ_eq]; norm_num
      hδ1 := by rw [hδ_eq]; norm_num
      F := F
      F' := F
      hFF' := fun t _ _ => ⟨le_rfl, F.mono (Nat.sub_le t 1)⟩
      μ := 0
      hμ := by simp
      b := fun _ _ _ _ => 1
      hb_meas := fun _ _ _ _ => measurable_const
      hb_norm := fun _ _ _ _ _ => by simp [dotProduct]
      r := fun t _ ω => (ω t).1
      a := fun _ _ => 0
      ha_meas' := fun _ _ _ => measurable_const
      hr_obs_meas := fun t ht _ =>
        measurable_fst.comp (Measurable.mono (comap_measurable (fun ω : Ω => ω t))
          (le_iSup₂_of_le t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩) le_rfl) le_rfl)
      hr_obs_meas' := fun t ht _ =>
        measurable_fst.comp (Measurable.mono (comap_measurable (fun ω : Ω => ω t))
          (le_iSup₂_of_le t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩) le_rfl) le_rfl)
      hr_sg := fun t ht1 ht2 _ => by
        simpa using hη_sg t ht1 ht2
      hη_sg := fun t ht1 ht2 => by
        simpa using hη_sg t ht1 ht2
      aStar := fun _ _ => 0
      haStar_meas := fun _ _ _ => measurable_const
      haStar_max := fun _ _ _ _ _ => le_rfl
      hΔ_le_one := fun _ _ _ _ _ => by simp
      invSqrt := fun t _ => Matrix.diagonal (fun _ : Fin 1 => (Real.sqrt (t : ℝ))⁻¹)
      hinvSqrt_meas := fun _ _ _ => measurable_const
      hinvSqrt_sq := fun t ht _ ω => by
        have hdes : tsDesignMat (fun _ (_ : Fin 1) (_ : Ω) (_ : Fin 1) => (1 : ℝ))
            (fun _ _ => (0 : Fin 1)) t ω = Matrix.diagonal (fun _ : Fin 1 => (t : ℝ)) := by
          ext i j; fin_cases i; fin_cases j
          simp only [tsDesignMat, Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply,
            Matrix.vecMulVec_apply, mul_one, Matrix.diagonal_apply_eq]
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          exact_mod_cast (show 1 + (t - 1) = t by omega)
        rw [hdes]
        symm; apply Matrix.inv_eq_right_inv
        ext i j; fin_cases i; fin_cases j
        simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply,
          Fin.zero_eta, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
        have hsq : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt (by positivity)
        have ht_ne : (t : ℝ) ≠ 0 := by positivity
        have hsq_ne : Real.sqrt (t : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [ht_ne, hsq_ne]
        rw [sq]; exact hsq.symm
      ζ := fun t ω _ => (ω t).2
      hζ_meas := fun t ht _ =>
        @measurable_pi_lambda Ω (Fin 1) (fun _ => ℝ) (F t) _ _ fun _ =>
          measurable_snd.comp (Measurable.mono (comap_measurable (fun ω : Ω => ω t))
            (le_iSup₂_of_le t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩) le_rfl) le_rfl)
      hζ_law := fun t _ _ => by
        have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => μ0) t
        have hmap1 : P.map (fun ω : Ω => (ω t).2) = gaussianReal 0 1 := by
          calc P.map (fun ω : Ω => (ω t).2) = (P.map (fun ω : Ω => ω t)).map Prod.snd :=
                (Measure.map_map measurable_snd (measurable_pi_apply t)).symm
            _ = μ0.map Prod.snd := by rw [hp.map_eq]
            _ = gaussianReal 0 1 := by simp [μ0, Measure.map_snd_prod]
        let f1 : ℝ → (Fin 1 → ℝ) := fun y _ => y
        have hmap2 : P.map (fun ω : Ω => f1 (ω t).2) = (gaussianReal 0 1).map f1 := by
          have hf1_m : Measurable f1 := Measurable.of_eval (fun _ => measurable_id)
          have h2_m : Measurable (fun ω : Ω => (ω t).2) := measurable_snd.comp (measurable_pi_apply t)
          rw [show (fun ω : Ω => f1 (ω t).2) = f1 ∘ (fun ω : Ω => (ω t).2) from rfl,
            ← Measure.map_map hf1_m h2_m, hmap1]
        have hf1 : (gaussianReal 0 1).map f1 = stdGaussVec 1 := by
          unfold stdGaussVec
          exact (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).symm.map_eq
        exact hmap2.trans hf1
      hζ_indep := fun t ht _ => by
        have hi := iIndepFun_infinitePi (P := fun _ : ℕ => μ0)
          (X := fun _ (p : ℝ × ℝ) => p) (fun _ => measurable_id)
        have hdisj : Disjoint ({t} : Set ℕ) (Finset.Icc 1 (t - 1) : Set ℕ) := by
          rw [Set.disjoint_singleton_left, Finset.mem_coe, Finset.mem_Icc]; omega
        have hsub : Indep (MeasurableSpace.comap (fun ω : Ω => ω t) inferInstance) (F (t - 1)) P := by
          simpa only [iSup_singleton, Finset.mem_coe] using
            indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi.iIndep hdisj
        exact indep_of_indep_of_le_left hsub (by
          rintro s ⟨u, hu, rfl⟩
          exact ⟨(fun p : ℝ × ℝ => (fun _ : Fin 1 => p.2)) ⁻¹' u,
            (Measurable.of_eval (fun _ => measurable_snd)) hu, rfl⟩)
      v := tsV 1 1 δ
      ha_max := fun _ _ _ _ i => by fin_cases i; exact le_rfl }
  have hT_ge1 : 1 ≤ T := by rw [hT_eq]; norm_num
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_ge1
  have hTm1_ge1 : 1 ≤ T - 1 := by rw [hT_eq]; norm_num
  have hTm1_pos : (0 : ℝ) < ((T - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hTm1_ge1
  have hEmu := (h 1 1 T 1 δ Ω P M (fun _ _ _ => rfl) T hT_ge1 le_rfl).1
  let eSum : Ω → ℝ := fun ω => ∑ τ ∈ Finset.Ico 1 T, (ω τ).1
  have heSum_law : P.map eSum = gaussianReal 0 ((T - 1 : ℕ) : ℝ≥0) := by
    let pr : Ω → (Fin (T - 1) → ℝ) := fun ω i => (ω (i.val + 1)).1
    have hpr_meas : Measurable pr :=
      Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply (i.val + 1)))
    have hpr_law : P.map pr = Measure.pi (fun _ : Fin (T - 1) => gaussianReal 0 1) := by
      have hm1 : P.map (fun ω (i : Fin (T - 1)) => ω (i.val + 1)) =
          Measure.pi (fun _ : Fin (T - 1) => μ0) :=
        infinitePi_map_fin_shift μ0 (T - 1)
      calc P.map pr = (P.map (fun ω (i : Fin (T - 1)) => ω (i.val + 1))).map
              (fun f i => (f i).1) :=
            (Measure.map_map (Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i)))
              (Measurable.of_eval (fun i => measurable_pi_apply _))).symm
        _ = (Measure.pi (fun _ : Fin (T - 1) => μ0)).map (fun f i => (f i).1) := by rw [hm1]
        _ = (Measure.infinitePi (fun _ : Fin (T - 1) => μ0)).map (fun f i => (f i).1) := by
            rw [Measure.infinitePi_eq_pi]
        _ = Measure.infinitePi (fun _ : Fin (T - 1) => μ0.map Prod.fst) :=
            Measure.infinitePi_map_pi (fun _ : Fin (T - 1) => μ0) (fun _ => (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)))
        _ = Measure.pi (fun _ : Fin (T - 1) => gaussianReal 0 1) := by
            rw [Measure.infinitePi_eq_pi]; simp [μ0, Measure.map_fst_prod]
    have hrew : eSum = (fun f : Fin (T - 1) → ℝ => ∑ i : Fin (T - 1), f i) ∘ pr := by
      ext ω; simp only [eSum, pr, Function.comp_apply]
      refine Finset.sum_bij (fun τ hτ => ⟨τ - 1, by rw [Finset.mem_Ico] at hτ; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb hab => by
          rw [Finset.mem_Ico] at ha hb
          have := congr_arg Fin.val hab; dsimp at this; omega)
        (fun i _ => ⟨i.val + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Fin.ext (Nat.add_sub_cancel i.val 1)⟩)
        (fun τ hτ => by
          rw [Finset.mem_Ico] at hτ; dsimp only; rw [Nat.sub_add_cancel hτ.1])
    rw [hrew, ← Measure.map_map (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) hpr_meas,
      hpr_law, gaussian_sum_law]
  let z : ℝ := Real.sqrt ((T : ℝ) / ((T - 1 : ℕ) : ℝ)) * (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1)
  have hz_pos : 0 < z := by simp only [z]; positivity
  have hbad_eq : P.real {ω | ¬ tsEmu M T ω} = (gaussianReal 0 1).real {x | |x| > z} := by
    have hstd_law : P.map (fun ω => eSum ω / Real.sqrt ((T - 1 : ℕ) : ℝ)) = gaussianReal 0 1 := by
      have hm_e : Measurable eSum := Finset.measurable_sum _ (fun τ _ => measurable_fst.comp (measurable_pi_apply τ))
      have hm_d : Measurable (fun x : ℝ => x / Real.sqrt ((T - 1 : ℕ) : ℝ)) := measurable_id.div_const _
      rw [show (fun ω => eSum ω / Real.sqrt ((T - 1 : ℕ) : ℝ)) =
          (fun x : ℝ => x / Real.sqrt ((T - 1 : ℕ) : ℝ)) ∘ eSum from rfl,
        ← Measure.map_map hm_d hm_e, heSum_law, gaussianReal_map_div_const]
      congr 1
      · simp
      · ext; simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_mk,
          Real.sq_sqrt hTm1_pos.le, div_self hTm1_pos.ne', NNReal.coe_one]
    have hset : {ω | ¬ tsEmu M T ω} =
        (fun ω => eSum ω / Real.sqrt ((T - 1 : ℕ) : ℝ)) ⁻¹' {x | |x| > z} := by
      ext ω
      have hdes : tsDesignMat M.b M.a T ω = Matrix.diagonal (fun _ : Fin 1 => (T : ℝ)) := by
        ext i j; fin_cases i; fin_cases j
        dsimp only [M, tsDesignMat]
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply,
          Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq, mul_one]
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        exact_mod_cast (show 1 + (T - 1) = T by omega)
      have hinv : (tsDesignMat M.b M.a T ω)⁻¹ = Matrix.diagonal (fun _ : Fin 1 => (T : ℝ)⁻¹) := by
        rw [hdes]; apply Matrix.inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
        simp [Matrix.diagonal_mul_diagonal, hT_pos.ne']
      simp only [tsEmu, not_forall, not_le, Set.mem_setOf_eq, Set.mem_preimage, Fin.exists_fin_one]
      have hmuhat : dotProduct (M.b T 0 ω) (tsMuHat M.b M.r M.a T ω) = eSum ω / (T : ℝ) := by
        unfold tsMuHat
        rw [hinv]
        simp only [M, dotProduct, Fin.sum_univ_one, one_mul, Matrix.mulVec_diagonal,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, eSum, div_eq_inv_mul]
      have hS : tsS M T 0 ω = 1 / Real.sqrt (T : ℝ) := by
        unfold tsS symNorm symQuadForm
        rw [hinv]
        simp only [M, dotProduct, Fin.sum_univ_one, one_mul, Matrix.mulVec_diagonal, mul_one,
          Real.sqrt_inv, one_div]
      have hzero : dotProduct (M.b T 0 ω) M.μ = 0 := by simp only [M, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [hmuhat, hS, hzero, sub_zero, abs_div, abs_of_pos hT_pos]
      have hsqT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
      have hsqTm1_pos : 0 < Real.sqrt ((T - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hTm1_pos
      have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
      simp only [tsEll, Nat.cast_one, one_mul, z, abs_div, abs_of_pos hsqTm1_pos, gt_iff_lt]
      rw [mul_one_div, div_lt_div_iff₀ hsqT_pos hT_pos, lt_div_iff₀ hsqTm1_pos]
      have hcancel : Real.sqrt ((T : ℝ) / ((T - 1 : ℕ) : ℝ)) *
          (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) * Real.sqrt ((T - 1 : ℕ) : ℝ) =
          Real.sqrt (T : ℝ) * (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) := by
        rw [Real.sqrt_div hT_pos.le]; field_simp [hsqTm1_pos.ne']
      rw [hcancel]
      have hl : (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) * (T : ℝ) =
          Real.sqrt (T : ℝ) * (Real.sqrt (T : ℝ) * (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1)) :=
        calc (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) * (T : ℝ)
            = (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by rw [hsqT]
          _ = _ := by ring
      rw [hl, mul_comm |eSum ω| (Real.sqrt (T : ℝ))]
      exact mul_lt_mul_iff_of_pos_left hsqT_pos
    have hm_div : Measurable (fun ω : Ω => eSum ω / Real.sqrt ((T - 1 : ℕ) : ℝ)) :=
      (Finset.measurable_sum _ (fun τ _ => measurable_fst.comp (measurable_pi_apply τ))).div_const _
    have hm_gt : MeasurableSet {x : ℝ | |x| > z} := measurableSet_lt measurable_const measurable_norm
    rw [hset, Measure.real, ← Measure.map_apply hm_div hm_gt, hstd_law, Measure.real]
  have hbad_le : P.real {ω | ¬ tsEmu M T ω} ≤ δ / (T : ℝ) ^ 2 := by
    have hcomp : P.real {ω | tsEmu M T ω} + P.real {ω | ¬ tsEmu M T ω} = 1 := by
      have hm_div : Measurable (fun ω : Ω => eSum ω / Real.sqrt ((T - 1 : ℕ) : ℝ)) :=
        (Finset.measurable_sum _ (fun τ _ => measurable_fst.comp (measurable_pi_apply τ))).div_const _
      have hm_gt : MeasurableSet {x : ℝ | |x| > z} := measurableSet_lt measurable_const measurable_norm
      have hm_bad : MeasurableSet {ω : Ω | ¬ tsEmu M T ω} := by
        have hdes : ∀ ω, tsDesignMat M.b M.a T ω = Matrix.diagonal (fun _ : Fin 1 => (T : ℝ)) := by
          intro ω; ext i j; fin_cases i; fin_cases j
          dsimp only [M, tsDesignMat]
          simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply,
            Matrix.vecMulVec_apply, Matrix.diagonal_apply_eq, mul_one]
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          exact_mod_cast (show 1 + (T - 1) = T by omega)
        have hinv : ∀ ω, (tsDesignMat M.b M.a T ω)⁻¹ = Matrix.diagonal (fun _ : Fin 1 => (T : ℝ)⁻¹) := by
          intro ω; rw [hdes ω]; apply Matrix.inv_eq_right_inv; ext i j; fin_cases i; fin_cases j
          simp [Matrix.diagonal_mul_diagonal, hT_pos.ne']
        have hset' : {ω : Ω | ¬ tsEmu M T ω} =
            (fun ω : Ω => eSum ω / Real.sqrt ((T - 1 : ℕ) : ℝ)) ⁻¹' {x : ℝ | |x| > z} := by
          ext ω
          simp only [tsEmu, not_forall, not_le, Set.mem_setOf_eq, Set.mem_preimage, Fin.exists_fin_one]
          have hmuhat : dotProduct (M.b T 0 ω) (tsMuHat M.b M.r M.a T ω) = eSum ω / (T : ℝ) := by
            unfold tsMuHat; rw [hinv ω]
            simp only [M, dotProduct, Fin.sum_univ_one, one_mul, Matrix.mulVec_diagonal,
              Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one, eSum, div_eq_inv_mul]
          have hS : tsS M T 0 ω = 1 / Real.sqrt (T : ℝ) := by
            unfold tsS symNorm symQuadForm; rw [hinv ω]
            simp only [M, dotProduct, Fin.sum_univ_one, one_mul, Matrix.mulVec_diagonal, mul_one,
              Real.sqrt_inv, one_div]
          have hzero : dotProduct (M.b T 0 ω) M.μ = 0 := by
            simp only [M, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
          rw [hmuhat, hS, hzero, sub_zero, abs_div, abs_of_pos hT_pos]
          have hsqT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
          have hsqTm1_pos : 0 < Real.sqrt ((T - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hTm1_pos
          have hsqT : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
          simp only [tsEll, Nat.cast_one, one_mul, z, abs_div, abs_of_pos hsqTm1_pos, gt_iff_lt]
          rw [mul_one_div, div_lt_div_iff₀ hsqT_pos hT_pos, lt_div_iff₀ hsqTm1_pos]
          have hcancel : Real.sqrt ((T : ℝ) / ((T - 1 : ℕ) : ℝ)) *
              (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) * Real.sqrt ((T - 1 : ℕ) : ℝ) =
              Real.sqrt (T : ℝ) * (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) := by
            rw [Real.sqrt_div hT_pos.le]; field_simp [hsqTm1_pos.ne']
          rw [hcancel]
          have hl : (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) * (T : ℝ) =
              Real.sqrt (T : ℝ) * (Real.sqrt (T : ℝ) * (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1)) := by
            calc (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) * (T : ℝ)
                = (Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1) * (Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ)) := by rw [hsqT]
              _ = _ := by ring
          rw [hl, mul_comm |eSum ω| (Real.sqrt (T : ℝ))]
          exact mul_lt_mul_iff_of_pos_left hsqT_pos
        rw [hset']; exact hm_div hm_gt
      have hdisj : Disjoint {ω : Ω | tsEmu M T ω} {ω : Ω | ¬ tsEmu M T ω} :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2 h1
      have hunion : {ω : Ω | tsEmu M T ω} ∪ {ω : Ω | ¬ tsEmu M T ω} = Set.univ := by
        ext ω; simp [em]
      rw [← measureReal_union hdisj hm_bad, hunion]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  rw [hbad_eq] at hbad_le
  have hlo := gaussian_abs_tail_lower z hz_pos
  have hineq := le_trans hlo hbad_le
  -- Check numerical contradiction at T = 10^8, δ = 10^-8:
  -- log(T^3/δ) = 32 * log 10 < 73.7, sqrt < 8.6, z < 1.0001 * 9.6 < 9.7
  -- z^2 / 2 < 47.1, log(T^2/δ) = 24 * log 10 > 55.2
  have hlog10_hi : Real.log 10 < (7 / 3 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2.7 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have h3 : (10 : ℝ) ^ 3 < (2.7 : ℝ) ^ 7 := by norm_num
    have h3' : ((10 : ℝ) ^ 3) ^ ((3 : ℝ)⁻¹) < ((2.7 : ℝ) ^ 7) ^ ((3 : ℝ)⁻¹) :=
      Real.rpow_lt_rpow (by norm_num) h3 (by norm_num)
    rw [← Real.rpow_natCast (10 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2.7 : ℝ) 7, ← Real.rpow_mul (by norm_num)] at h3'
    have h10_lt : (10 : ℝ) < (2.7 : ℝ) ^ (7 / 3 : ℝ) := by
      simpa [show (3 : ℝ) * (3 : ℝ)⁻¹ = 1 by norm_num,
        show (7 : ℝ) * (3 : ℝ)⁻¹ = 7 / 3 by norm_num] using h3'
    calc (10 : ℝ) < (2.7 : ℝ) ^ (7 / 3 : ℝ) := h10_lt
      _ < (Real.exp 1) ^ (7 / 3 : ℝ) := Real.rpow_lt_rpow (by norm_num) he1 (by norm_num)
      _ = Real.exp (7 / 3 : ℝ) := by rw [← Real.exp_mul]; norm_num
  have hlog10_lo : (2.3 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he1 : Real.exp 1 < (2.72 : ℝ) := by have := Real.exp_one_lt_d9; linarith
    have h10 : (2.72 : ℝ) ^ 23 < (10 : ℝ) ^ 10 := by norm_num
    have h10' : ((2.72 : ℝ) ^ 23) ^ ((10 : ℝ)⁻¹) < ((10 : ℝ) ^ 10) ^ ((10 : ℝ)⁻¹) :=
      Real.rpow_lt_rpow (by norm_num) h10 (by norm_num)
    rw [← Real.rpow_natCast (2.72 : ℝ) 23, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (10 : ℝ) 10, ← Real.rpow_mul (by norm_num)] at h10'
    have h23 : (2.72 : ℝ) ^ (23 / 10 : ℝ) < 10 := by
      simpa [show (23 : ℝ) * (10 : ℝ)⁻¹ = 23 / 10 by norm_num,
        show (10 : ℝ) * (10 : ℝ)⁻¹ = 1 by norm_num] using h10'
    calc Real.exp (2.3 : ℝ) = (Real.exp 1) ^ (23 / 10 : ℝ) := by rw [← Real.exp_mul]; norm_num
      _ < (2.72 : ℝ) ^ (23 / 10 : ℝ) := Real.rpow_lt_rpow (Real.exp_pos _).le he1 (by norm_num)
      _ < 10 := h23
  have hz_ub : z < 10 := by
    have hlog32 : Real.log ((T : ℝ) ^ 3 / δ) = 32 * Real.log 10 := by
      have : (T : ℝ) ^ 3 / δ = (10 : ℝ) ^ (32 : ℕ) := by rw [hT_eq, hδ_eq]; norm_num
      rw [this, Real.log_pow]; norm_num
    have hsq32 : Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) < 8.7 := by
      rw [hlog32, Real.sqrt_lt' (by norm_num)]; linarith
    have hrat : Real.sqrt ((T : ℝ) / ((T - 1 : ℕ) : ℝ)) < 1.01 := by
      rw [Real.sqrt_lt' (by norm_num)]; rw [hT_eq]; norm_num
    simp only [z]; nlinarith [Real.sqrt_nonneg ((T : ℝ) / ((T - 1 : ℕ) : ℝ))]
  have hz_lb : 1 ≤ z := by
    simp only [z]
    have h1 : 1 ≤ Real.sqrt ((T : ℝ) / ((T - 1 : ℕ) : ℝ)) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by rw [hT_eq]; norm_num)
    have h2 : 1 ≤ Real.sqrt (Real.log ((T : ℝ) ^ 3 / δ)) + 1 := by
      linarith [Real.sqrt_nonneg (Real.log ((T : ℝ) ^ 3 / δ))]
    nlinarith
  have hpi_ub : Real.sqrt (2 / Real.pi) ≥ 1 / 2 := by
    rw [ge_iff_le, Real.le_sqrt (by norm_num) (by positivity)]
    rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_lt_four]
  have hfrac : z / (z ^ 2 + 1) ≥ 1 / 11 := by
    rw [ge_iff_le, div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have htarget_eq : δ / (T : ℝ) ^ 2 = Real.exp (-(24 * Real.log 10)) := by
    rw [Real.exp_neg, show (24 : ℝ) * Real.log 10 = ((24 : ℕ) : ℝ) * Real.log 10 by push_cast; rfl,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hT_eq, hδ_eq]; norm_num
  have hlog_cmp : (24 * Real.log 10) - z ^ 2 / 2 > 5 := by nlinarith
  have hexp_ratio : 22 < Real.exp (-(z ^ 2) / 2) / (δ / (T : ℝ) ^ 2) := by
    rw [htarget_eq, ← Real.exp_sub, show -(z ^ 2) / 2 - -(24 * Real.log 10) =
        24 * Real.log 10 - z ^ 2 / 2 by ring]
    have he5 : (22 : ℝ) < Real.exp 5 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (22 : ℝ) < 2 ^ 5 := by norm_num
        _ < (Real.exp 1) ^ 5 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    exact lt_trans he5 (Real.exp_lt_exp.mpr hlog_cmp)
  have hfinal : (δ / (T : ℝ) ^ 2) <
      Real.sqrt (2 / Real.pi) * (z / (z ^ 2 + 1)) * Real.exp (-(z ^ 2) / 2) := by
    have hcoeff : (1 / 22 : ℝ) ≤ Real.sqrt (2 / Real.pi) * (z / (z ^ 2 + 1)) := by nlinarith
    have hpos : 0 < δ / (T : ℝ) ^ 2 := by rw [hT_eq, hδ_eq]; norm_num
    have hmul := (lt_div_iff₀ hpos).mp hexp_ratio
    nlinarith
  linarith

-- ============================================================
-- Part 8: Refutation of claim_3 (Lemma 2, R=1, t=1, δ=99/100)
-- ============================================================

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  let δ : ℝ := 99 / 100
  let Ω := ℝ
  let P : Measure Ω := gaussianReal 0 1
  let F : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k => if k = 0 then ⊥ else inferInstance
      mono' := fun i j hij => by
        by_cases hi : i = 0
        · simp [hi]
        · have hj : j ≠ 0 := by omega
          simp [hi, hj]
      le' := fun k => by by_cases hk : k = 0 <;> simp [hk] }
  let M : LinearContextualTS 1 1 1 1 δ Ω P :=
    { hd := one_pos
      hN := one_pos
      hR := by norm_num
      hδ0 := by simp [δ]
      hδ1 := by simp [δ]; norm_num
      F := F
      F' := F
      hFF' := fun t ht1 ht2 => by
        have : t = 1 := by omega
        subst this; simp [F]
      μ := fun _ => 1
      hμ := by simp [dotProduct]
      b := fun _ _ _ _ => 1
      hb_meas := fun _ _ _ _ => measurable_const
      hb_norm := fun _ _ _ _ _ => by simp [dotProduct]
      r := fun _ _ _ => 1
      a := fun _ _ => 0
      ha_meas' := fun _ _ _ => measurable_const
      hr_obs_meas := fun _ _ _ => measurable_const
      hr_obs_meas' := fun _ _ _ => measurable_const
      hr_sg := fun _ _ _ _ => by
        refine ⟨by simp [dotProduct], by simp [dotProduct, condExp_zero]; rfl, fun lam => ⟨by simp [dotProduct], ?_⟩⟩
        simp only [dotProduct, Fin.sum_univ_one, mul_one, sub_self, mul_zero, Real.exp_zero]
        rw [condExp_const (F.le _)]
        filter_upwards with ω
        exact Real.one_le_exp (by positivity)
      hη_sg := fun _ _ _ => by
        refine ⟨by simp [dotProduct], by simp [dotProduct, condExp_zero]; rfl, fun lam => ⟨by simp [dotProduct], ?_⟩⟩
        simp only [dotProduct, Fin.sum_univ_one, mul_one, sub_self, mul_zero, Real.exp_zero]
        rw [condExp_const (F.le _)]
        filter_upwards with ω
        exact Real.one_le_exp (by positivity)
      aStar := fun _ _ => 0
      haStar_meas := fun _ _ _ => measurable_const
      haStar_max := fun _ _ _ _ _ => le_rfl
      hΔ_le_one := fun _ _ _ _ _ => by simp
      invSqrt := fun _ _ => 1
      hinvSqrt_meas := fun _ _ _ => measurable_const
      hinvSqrt_sq := fun t ht1 ht2 _ => by
        have : t = 1 := by omega
        subst this; simp [tsDesignMat]
      ζ := fun _ ω _ => ω
      hζ_meas := fun t ht1 ht2 => by
        have : t = 1 := by omega
        subst this
        change Measurable (fun ω : ℝ => fun (_ : Fin 1) => ω)
        exact Measurable.of_eval (fun _ => measurable_id)
      hζ_law := fun _ _ _ => by
        unfold stdGaussVec
        exact (measurePreserving_funUnique (gaussianReal 0 1) (Fin 1)).symm.map_eq
      hζ_indep := fun t ht1 ht2 => by
        have : t = 1 := by omega
        subst this; simp only [Nat.sub_self, F, ite_true]
        exact indep_bot_right _
      v := tsV 1 1 δ
      ha_max := fun _ _ _ _ i => by fin_cases i; exact le_rfl }
  have hpB := h 1 1 1 1 δ Ω P M (fun _ _ _ => rfl) 1 le_rfl le_rfl
  have hEmu : ∀ ω : Ω, tsEmu M 1 ω := by
    intro ω i; fin_cases i
    simp only [M, tsMuHat, tsDesignMat, Finset.Ico_self, Finset.sum_empty, add_zero, inv_one,
      Matrix.mulVec_zero, tsS, symNorm, symQuadForm, Matrix.mulVec_one, dotProduct,
      Fin.sum_univ_one, mul_one, mul_zero, zero_sub, abs_neg, abs_one, Real.sqrt_one,
      tsEll, Nat.cast_one, one_pow, one_mul]
    simp only [Pi.zero_apply, zero_sub, abs_neg, abs_one, Matrix.one_mulVec, Real.sqrt_one, mul_one]
    linarith [Real.sqrt_nonneg (Real.log (1 / δ))]
  set z : ℝ := 1 / tsV 1 1 δ 1
  have hv_pos : 0 < tsV 1 1 δ 1 := by
    simp only [tsV, Nat.cast_one, mul_one, one_mul]
    exact Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by simp [δ]; norm_num)))
  have hz_pos : 0 < z := div_pos one_pos hv_pos
  have hset_eq : {ω' : Ω |
      tsTheta M 1 (M.aStar 1 ω') ω' > dotProduct (M.b 1 (M.aStar 1 ω') ω') M.μ} =
      Set.Ioi z := by
    ext ω'
    simp only [Set.mem_setOf_eq, Set.mem_Ioi, M, tsTheta, tsMuTilde, tsMuHat, tsDesignMat,
      Finset.Ico_self, Finset.sum_empty, add_zero, inv_one, Matrix.mulVec_zero, zero_add,
      Matrix.mulVec_one, dotProduct, Fin.sum_univ_one, one_mul, mul_one, Pi.smul_apply, smul_eq_mul, z]
    simp only [Matrix.one_mulVec]; exact (div_lt_iff₀' hv_pos).symm
  have hcond : P[Set.indicator {ω' : Ω |
      tsTheta M 1 (M.aStar 1 ω') ω' > dotProduct (M.b 1 (M.aStar 1 ω') ω') M.μ} 1 | M.F 0] =ᵐ[P]
      fun _ => P.real (Set.Ioi z) := by
    rw [hset_eq]
    have hF0 : M.F 0 = ⊥ := by simp [M, F]
    rw [hF0, condExp_bot (μ := P)]
    filter_upwards with ω
    rw [integral_indicator_one measurableSet_Ioi]
  have hprob_ge : tsProbP ≤ P.real (Set.Ioi z) := by
    have hboth := hpB.and hcond
    rcases hboth.exists with ⟨ω, h1, h2⟩
    have := h1 (hEmu ω)
    linarith
  have hub := gaussian_right_tail_le_exp_half z hz_pos
  have hln_ub : Real.log (1 / δ) < 1 / 90 := by
    have h1 : (1 / δ : ℝ) = 100 / 99 := by simp [δ]
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 99)
    linarith
  have hz_gt : 3 < z := by
    have hv_lt : tsV 1 1 δ 1 < 1 / 3 := by
      simp only [tsV, Nat.cast_one, mul_one, one_mul]
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    simp only [z]
    rw [lt_div_iff₀ hv_pos]; linarith
  have hcontra : (1 / (Real.sqrt (2 * Real.pi) * z)) * Real.exp (-(z ^ 2) / 2) < tsProbP := by
    unfold tsProbP
    have hsq2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
    have hexp_lt : Real.exp (-(z ^ 2) / 2) < Real.exp (-4) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hinv_e4 : Real.exp (-4 : ℝ) = (Real.exp 1)⁻¹ ^ 4 := by
      rw [Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul, inv_pow]
    have he3 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have he3_lt : (Real.exp 1)⁻¹ ^ 3 < 1 / 8 := by
      rw [inv_pow]
      have : (8 : ℝ) < (Real.exp 1) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he3 (by norm_num) (by norm_num)
      rw [one_div]; exact inv_strictAnti₀ (by norm_num) this
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : 1 / (Real.sqrt 2 * Real.sqrt Real.pi * z) < 1 / Real.sqrt Real.pi := by
      apply one_div_lt_one_div_of_lt hsqp
      have h13 : (1 : ℝ) < Real.sqrt 2 * z := by nlinarith
      nlinarith
    calc 1 / (Real.sqrt 2 * Real.sqrt Real.pi * z) * Real.exp (-(z ^ 2) / 2)
        < (1 / Real.sqrt Real.pi) * Real.exp (-4) := by
            apply mul_lt_mul' h1.le hexp_lt (Real.exp_pos _).le (by positivity)
      _ = (1 / Real.sqrt Real.pi) * (Real.exp 1)⁻¹ * (Real.exp 1)⁻¹ ^ 3 := by rw [hinv_e4]; ring
      _ < (1 / Real.sqrt Real.pi) * (Real.exp 1)⁻¹ * (1 / 8) := by
            apply mul_lt_mul_of_pos_left he3_lt (by positivity)
      _ < 1 / (4 * Real.exp 1 * Real.sqrt Real.pi) := by
            have : (1 / Real.sqrt Real.pi) * (Real.exp 1)⁻¹ * (1 / 8) =
                1 / (8 * Real.exp 1 * Real.sqrt Real.pi) := by field_simp
            rw [this]
            apply one_div_lt_one_div_of_lt (by positivity)
            nlinarith [Real.exp_pos 1]
  linarith

-- ============================================================
-- Part 9: Realizable R = 10^-5 counterexample (refutes claims 4, 5, 6)
-- ============================================================

private lemma tsProbP_bounds : (1 / 100 : ℝ) < tsProbP ∧ tsProbP > 1 / 20 := by
  have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hpi2 : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
  have he272 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hpi18 : Real.sqrt Real.pi < 1.8 := by
    rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_d2]
  constructor
  · unfold tsProbP; rw [lt_div_iff₀ (by positivity)]
    have hmul : Real.exp 1 * Real.sqrt Real.pi < 3 * 2 :=
      mul_lt_mul he3 hpi2.le (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num)
    linarith
  · unfold tsProbP; rw [gt_iff_lt, lt_div_iff₀ (by positivity)]
    have hmul : Real.exp 1 * Real.sqrt Real.pi < 2.72 * 1.8 :=
      mul_lt_mul he272 hpi18.le (Real.sqrt_pos.mpr Real.pi_pos) (by norm_num)
    linarith

private lemma gaussian_tail_20_le : (gaussianReal 0 1).real (Set.Ioi 20) ≤ 1 / 10000 := by
  have h1 : 1 / (Real.sqrt (2 * Real.pi) * 20) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 1 ≤ Real.sqrt (2 * Real.pi) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.pi_gt_three]
    linarith
  have h2 : Real.exp (-(20 ^ 2) / 2) ≤ 1 / 10000 := by
    rw [show -(20 ^ 2) / 2 = (-200 : ℝ) by norm_num, Real.exp_neg, one_div]
    apply inv_anti₀ (by norm_num)
    have h100 : (101 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
    calc (10000 : ℝ) ≤ 101 * 101 := by norm_num
      _ ≤ Real.exp 100 * Real.exp 100 := mul_le_mul h100 h100 (by norm_num) (Real.exp_pos _).le
      _ = Real.exp 200 := by rw [← Real.exp_add]; norm_num
  calc (gaussianReal 0 1).real (Set.Ioi 20)
      ≤ (1 / (Real.sqrt (2 * Real.pi) * 20)) * Real.exp (-(20 ^ 2) / 2) :=
        gaussian_right_tail_le_exp_half 20 (by norm_num)
    _ ≤ 1 * (1 / 10000) := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
    _ = 1 / 10000 := one_mul _

private lemma r_tiny_mat_facts (u : Fin 2 → ℝ) (hu_norm : dotProduct u u = 1) :
    let Bmat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((t - 1 : ℕ) : ℝ) • Matrix.vecMulVec u u
    let invSqrtMat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((Real.sqrt (t : ℝ))⁻¹ - 1) • Matrix.vecMulVec u u
    (Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u) ∧
    (∀ t, 1 ≤ t → (Bmat t)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (((t - 1 : ℕ) : ℝ) / (t : ℝ)) • Matrix.vecMulVec u u) ∧
    (∀ t, 1 ≤ t → invSqrtMat t * (invSqrtMat t)ᵀ = (Bmat t)⁻¹) := by
  intro Bmat invSqrtMat
  have hU2 : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two]
    have := hu_norm; simp only [dotProduct, Fin.sum_univ_two] at this
    have huu : u 0 * u 0 + u 1 * u 1 = 1 := this
    calc u i * u 0 * (u 0 * u j) + u i * u 1 * (u 1 * u j)
        = u i * u j * (u 0 * u 0 + u 1 * u 1) := by ring
      _ = u i * u j := by rw [huu, mul_one]
  have hBinv : ∀ t, 1 ≤ t →
      (Bmat t)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (((t - 1 : ℕ) : ℝ) / (t : ℝ)) • Matrix.vecMulVec u u := by
    intro t ht; apply Matrix.inv_eq_right_inv
    simp only [Bmat, mul_sub, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hU2]
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    have hcoeff : ((t - 1 : ℕ) : ℝ) - ((t - 1 : ℕ) : ℝ) / (t : ℝ) -
        ((t - 1 : ℕ) : ℝ) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) = 0 := by
      have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
      rw [hsub]; field_simp [ht_ne]; ring
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [congr_arg (fun c => c * Matrix.vecMulVec u u i j) hcoeff]
  have hinvSqrt_sq : ∀ t, 1 ≤ t → invSqrtMat t * (invSqrtMat t)ᵀ = (Bmat t)⁻¹ := by
    intro t ht
    have hUt : (Matrix.vecMulVec u u)ᵀ = Matrix.vecMulVec u u := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    rw [hBinv t ht]
    simp only [invSqrtMat, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hUt,
      add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU2]
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hcoeff : ((Real.sqrt (t : ℝ))⁻¹ - 1) + ((Real.sqrt (t : ℝ))⁻¹ - 1) +
        ((Real.sqrt (t : ℝ))⁻¹ - 1) * ((Real.sqrt (t : ℝ))⁻¹ - 1) =
        -(((t - 1 : ℕ) : ℝ) / (t : ℝ)) := by
      have hsq : (Real.sqrt (t : ℝ))⁻¹ ^ 2 = (t : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt ht_pos.le]
      have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
      have halg : ((Real.sqrt (t : ℝ))⁻¹ - 1) + ((Real.sqrt (t : ℝ))⁻¹ - 1) +
          ((Real.sqrt (t : ℝ))⁻¹ - 1) * ((Real.sqrt (t : ℝ))⁻¹ - 1) =
          (Real.sqrt (t : ℝ))⁻¹ ^ 2 - 1 := by ring
      rw [halg, hsq, hsub]; field_simp [ht_pos.ne']; ring
    ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linarith [congr_arg (fun c => c * Matrix.vecMulVec u u i j) hcoeff]
  exact ⟨hU2, hBinv, hinvSqrt_sq⟩

private lemma r_tiny_num_bounds {T : ℕ} {R δ : ℝ}
    (hT_eq : T = 100000) (hR_eq : R = 1 / 100000) (hδ_eq : δ = 1 / 2) :
    Real.log (T : ℝ) < 12 ∧ tsV 2 R δ T < 2 / 10000 ∧
    1 ≤ tsEll 2 R δ T ∧ tsEll 2 R δ T < 101 / 100 ∧ tsG 2 2 R δ T < 103 / 100 := by
  have hlogT_ub : Real.log (T : ℝ) < 12 := by
    rw [Real.log_lt_iff_lt_exp (by rw [hT_eq]; norm_num)]
    have he1 : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    calc (T : ℝ) = 100000 := by rw [hT_eq]; norm_num
      _ < (2.7 : ℝ) ^ 12 := by norm_num
      _ < (Real.exp 1) ^ 12 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog2_ub : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; have := Real.exp_one_gt_d9; linarith
  have hv_ub : tsV 2 R δ T < 2 / 10000 := by
    simp only [tsV, Nat.cast_ofNat, hR_eq, hδ_eq]
    have hlog : Real.log ((T : ℝ) / (1 / 2)) = Real.log (T : ℝ) + Real.log 2 := by
      rw [show (T : ℝ) / (1 / 2) = (T : ℝ) * 2 by ring, Real.log_mul (by rw [hT_eq]; norm_num) (by norm_num)]
    have hsq : Real.sqrt (9 * 2 * Real.log ((T : ℝ) / (1 / 2))) < 20 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num at hlog ⊢; linarith
    linarith
  have hell_lb : 1 ≤ tsEll 2 R δ T := by
    simp only [tsEll]
    have hnn : 0 ≤ R * Real.sqrt (2 * Real.log ((T : ℝ) ^ 3 / δ)) :=
      mul_nonneg (by rw [hR_eq]; norm_num) (Real.sqrt_nonneg _)
    linarith
  have hell_ub : tsEll 2 R δ T < 101 / 100 := by
    simp only [tsEll, Nat.cast_ofNat, hR_eq, hδ_eq]
    have hlog : Real.log ((T : ℝ) ^ 3 / (1 / 2)) = 3 * Real.log (T : ℝ) + Real.log 2 := by
      rw [show (T : ℝ) ^ 3 / (1 / 2) = (T : ℝ) ^ 3 * 2 by ring,
        Real.log_mul (by rw [hT_eq]; norm_num) (by norm_num), Real.log_pow]; norm_num
    have hsq : Real.sqrt (2 * Real.log ((T : ℝ) ^ 3 / (1 / 2))) < 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num at hlog ⊢; linarith
    linarith
  have hg_ub : tsG 2 2 R δ T < 103 / 100 := by
    unfold tsG
    have hmin_le : min (Real.sqrt (4 * ((2 : ℕ) : ℝ) * Real.log (T : ℝ)))
        (Real.sqrt (4 * Real.log ((T : ℝ) * ((2 : ℕ) : ℝ)))) ≤ 10 := by
      apply le_trans (min_le_left _ _)
      rw [Real.sqrt_le_left (by norm_num)]; push_cast; linarith
    have hv_nn : 0 ≤ tsV 2 R δ T := by unfold tsV; positivity
    calc min (Real.sqrt (4 * ((2 : ℕ) : ℝ) * Real.log (T : ℝ)))
          (Real.sqrt (4 * Real.log ((T : ℝ) * ((2 : ℕ) : ℝ)))) * tsV 2 R δ T + tsEll 2 R δ T
        ≤ 10 * tsV 2 R δ T + tsEll 2 R δ T := by linarith [mul_le_mul_of_nonneg_right hmin_le hv_nn]
      _ < 10 * (2 / 10000) + 101 / 100 := by linarith [hv_ub, hell_ub]
      _ < 103 / 100 := by norm_num
  exact ⟨hlogT_ub, hv_ub, hell_lb, hell_ub, hg_ub⟩

private lemma r_tiny_hpr0_bound {T : ℕ} {R δ eps : ℝ}
    (hT_eq : T = 100000) (hR_eq : R = 1 / 100000) (hδ_eq : δ = 1 / 2) (heps_eq : eps = 1 / 100)
    (hv_ub : tsV 2 R δ T < 2 / 10000) :
    let u0 : ℝ := Real.sqrt (1 - eps ^ 2)
    let u1 : ℝ := eps
    let u : Fin 2 → ℝ := ![u0, u1]
    let Bmat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((t - 1 : ℕ) : ℝ) • Matrix.vecMulVec u u
    let invSqrtMat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
      (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((Real.sqrt (t : ℝ))⁻¹ - 1) • Matrix.vecMulVec u u
    let hatMuVec : ℕ → Fin 2 → ℝ := fun t => (((t - 1 : ℕ) : ℝ) / (t : ℝ) * eps) • u
    let decFun : (Fin 2 → ℝ) → Fin 2 := fun y =>
      if dotProduct ![0, 1] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec y) ≥
         dotProduct ![1, 0] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec y)
      then 0 else 1
    let aFun : ℕ → (ℕ → Fin 2 → ℝ) → Fin 2 := fun t ω => if t < T then 0 else decFun (ω T)
    (∀ t, 1 ≤ t → (Bmat t)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (((t - 1 : ℕ) : ℝ) / (t : ℝ)) • Matrix.vecMulVec u u) →
    (∀ t, 1 ≤ t → invSqrtMat t * (invSqrtMat t)ᵀ = (Bmat t)⁻¹) →
    (Measure.infinitePi (fun _ : ℕ => stdGaussVec 2)).real {ω | aFun T ω = 0} ≤ 1 / 10000 := by
  intro u0 u1 u Bmat invSqrtMat hatMuVec decFun aFun hBinv hinvSqrt_sq
  let Ω := ℕ → Fin 2 → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ => stdGaussVec 2)
  let w0 : Fin 2 → ℝ := ((invSqrtMat T)ᵀ).mulVec (![0, 1] - ![1, 0])
  have hw0_norm_le : dotProduct w0 w0 ≤ 2 := by
    have hsq : dotProduct w0 w0 = symQuadForm (Bmat T)⁻¹ (![0, 1] - ![1, 0]) := by
      unfold symQuadForm
      rw [← hinvSqrt_sq T (by rw [hT_eq]; norm_num)]
      calc dotProduct (((invSqrtMat T)ᵀ).mulVec (![0, 1] - ![1, 0]))
              (((invSqrtMat T)ᵀ).mulVec (![0, 1] - ![1, 0]))
          = dotProduct (Matrix.vecMul (((invSqrtMat T)ᵀ).mulVec (![0, 1] - ![1, 0])) (invSqrtMat T)ᵀ)
              (![0, 1] - ![1, 0]) := Matrix.dotProduct_mulVec _ _ _
        _ = dotProduct ((invSqrtMat T).mulVec (((invSqrtMat T)ᵀ).mulVec (![0, 1] - ![1, 0])))
              (![0, 1] - ![1, 0]) := by rw [Matrix.vecMul_transpose]
        _ = dotProduct (![0, 1] - ![1, 0])
              ((invSqrtMat T * (invSqrtMat T)ᵀ).mulVec (![0, 1] - ![1, 0])) := by
              rw [Matrix.mulVec_mulVec, dotProduct_comm]
    have hTpos : 1 ≤ T := by rw [hT_eq]; norm_num
    rw [hsq, hBinv T hTpos]
    simp only [symQuadForm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hdiff2 : dotProduct (![0, 1] - ![1, 0] : Fin 2 → ℝ) (![0, 1] - ![1, 0]) = 2 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    have hvec_nn : 0 ≤ dotProduct (![0, 1] - ![1, 0] : Fin 2 → ℝ)
        ((Matrix.vecMulVec u u).mulVec (![0, 1] - ![1, 0])) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_two]
      nlinarith [sq_nonneg ((![0, 1] - ![1, 0] : Fin 2 → ℝ) 0 * u 0 +
        (![0, 1] - ![1, 0] : Fin 2 → ℝ) 1 * u 1)]
    rw [hdiff2]
    nlinarith [show 0 ≤ (((T - 1 : ℕ) : ℝ) / (T : ℝ)) by positivity]
  have hv_pos : 0 < tsV 2 R δ T := by
    unfold tsV; rw [hR_eq, hδ_eq, hT_eq]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos (by norm_num) (Real.log_pos (by norm_num))))
  have hpr0_le : P.real {ω | aFun T ω = 0} ≤ 1 / 10000 := by
    have hsub : {ω | aFun T ω = 0} ⊆
        {ω | dotProduct w0 (ω T) ≥ 9 / 1000 / tsV 2 R δ T} := by
      intro ω hω
      rw [Set.mem_setOf_eq] at hω
      simp only [aFun, lt_irrefl, ite_false, decFun] at hω
      by_cases hcmp : dotProduct ![0, 1] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec (ω T)) ≥
            dotProduct ![1, 0] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec (ω T))
      · have hlin : dotProduct (![0, 1] - ![1, 0]) (hatMuVec T) +
            tsV 2 R δ T * dotProduct w0 (ω T) ≥ 0 := by
          have hsub_dp : dotProduct (![0, 1] - ![1, 0])
              (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec (ω T)) =
              dotProduct ![0, 1] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec (ω T)) -
              dotProduct ![1, 0] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec (ω T)) :=
            sub_dotProduct _ _ _
          have h1 : dotProduct (![0, 1] - ![1, 0]) ((invSqrtMat T).mulVec (ω T)) =
              dotProduct w0 (ω T) := by
            rw [Matrix.dotProduct_mulVec]
            exact congr_arg (fun v => dotProduct v (ω T)) (Matrix.mulVec_transpose (invSqrtMat T) _).symm
          have hadd_dp : dotProduct (![0, 1] - ![1, 0])
              (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec (ω T)) =
              dotProduct (![0, 1] - ![1, 0]) (hatMuVec T) + tsV 2 R δ T * dotProduct w0 (ω T) := by
            rw [dotProduct_add]
            congr 1
            rw [dotProduct_smul, smul_eq_mul, h1]
          linarith
        have hgap : dotProduct (![0, 1] - ![1, 0]) (hatMuVec T) ≤ -(9 / 1000) := by
          simp only [sub_dotProduct, hatMuVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
            smul_eq_mul, u, u0, u1, Matrix.cons_val_zero, Matrix.cons_val_one,
            zero_mul, one_mul, zero_add, add_zero]
          have hu0_gt : 99 / 100 ≤ Real.sqrt (1 - eps ^ 2) := by
            rw [Real.le_sqrt (by norm_num) (by rw [heps_eq]; norm_num)]
            rw [heps_eq]; norm_num
          rw [heps_eq] at hu0_gt
          rw [hT_eq, heps_eq]
          norm_num at hu0_gt ⊢
          linarith
        rw [Set.mem_setOf_eq, ge_iff_le, div_le_iff₀ hv_pos]
        linarith
      · rw [if_neg hcmp] at hω; exact absurd hω (by decide)
    have hnorm_pos_or_zero : dotProduct w0 w0 = 0 ∨ 0 < dotProduct w0 w0 :=
      ((by
        simp only [dotProduct, Fin.sum_univ_two]
        nlinarith [mul_self_nonneg (w0 0), mul_self_nonneg (w0 1)] : 0 ≤ dotProduct w0 w0).eq_or_lt).imp Eq.symm id
    rcases hnorm_pos_or_zero with hw0 | hwpos
    · have hzero : w0 = 0 := by
        simp only [dotProduct, Fin.sum_univ_two] at hw0
        have h0 : w0 0 = 0 := by nlinarith [mul_self_nonneg (w0 0), mul_self_nonneg (w0 1)]
        have h1 : w0 1 = 0 := by nlinarith [mul_self_nonneg (w0 0), mul_self_nonneg (w0 1)]
        ext i; fin_cases i
        · exact h0
        · exact h1
      have hempty : {ω : Ω | dotProduct w0 (ω T) ≥ 9 / 1000 / tsV 2 R δ T} = ∅ := by
        ext ω; simp [hzero]; positivity
      calc P.real {ω | aFun T ω = 0} ≤ P.real ∅ := by rw [← hempty]; exact measureReal_mono hsub
        _ = 0 := by simp
        _ ≤ 1 / 10000 := by norm_num
    · set nw := Real.sqrt (dotProduct w0 w0)
      have hnw_pos : 0 < nw := Real.sqrt_pos.mpr hwpos
      have hnw_le : nw ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; linarith
      let wu : Fin 2 → ℝ := nw⁻¹ • w0
      have hwu : dotProduct wu wu = 1 := by
        simp only [wu, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← mul_assoc, ← mul_inv, ← sq, show nw ^ 2 = dotProduct w0 w0 from Real.sq_sqrt hwpos.le]
        exact inv_mul_cancel₀ hwpos.ne'
      have hlaw_wu : P.map (fun ω => dotProduct wu (ω T)) = gaussianReal 0 1 := by
        have h1 : P.map (fun ω => ω T) = stdGaussVec 2 :=
          (measurePreserving_eval_infinitePi (fun _ : ℕ => stdGaussVec 2) T).map_eq
        have hdp_m : Measurable (fun x : Fin 2 → ℝ => dotProduct wu x) := by
          unfold dotProduct
          exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (measurable_pi_apply i))
        calc P.map (fun ω => dotProduct wu (ω T))
            = (P.map (fun ω => ω T)).map (fun x => dotProduct wu x) :=
              (Measure.map_map hdp_m (measurable_pi_apply T)).symm
          _ = (stdGaussVec 2).map (fun x => dotProduct wu x) := by rw [h1]
          _ = gaussianReal 0 1 := stdGaussVec_map_dotProduct wu hwu
      have hsub2 : {ω : Ω | dotProduct w0 (ω T) ≥ 9 / 1000 / tsV 2 R δ T} ⊆
          {ω : Ω | dotProduct wu (ω T) > 20} := by
        intro ω hω; simp only [Set.mem_setOf_eq, ge_iff_le] at hω ⊢
        have : dotProduct wu (ω T) = nw⁻¹ * dotProduct w0 (ω T) := by
          simp [wu, smul_dotProduct]
        rw [this]
        have hfrac : 20 < 9 / 1000 / (2 * tsV 2 R δ T) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        calc (20 : ℝ) < 9 / 1000 / (2 * tsV 2 R δ T) := hfrac
          _ ≤ 9 / 1000 / (nw * tsV 2 R δ T) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
          _ = nw⁻¹ * (9 / 1000 / tsV 2 R δ T) := by field_simp
          _ ≤ nw⁻¹ * dotProduct w0 (ω T) := mul_le_mul_of_nonneg_left hω (by positivity)
      have hm_wu : Measurable (fun ω : Ω => dotProduct wu (ω T)) := by
        unfold dotProduct
        exact Finset.measurable_sum _ (fun i _ => measurable_const.mul ((measurable_pi_apply i).comp (measurable_pi_apply T)))
      calc P.real {ω | aFun T ω = 0}
          ≤ P.real {ω | dotProduct wu (ω T) > 20} := measureReal_mono (hsub.trans hsub2)
        _ = (gaussianReal 0 1).real (Set.Ioi 20) := by
            have hpre : {ω : Ω | dotProduct wu (ω T) > 20} =
                (fun ω : Ω => dotProduct wu (ω T)) ⁻¹' Set.Ioi 20 := rfl
            rw [Measure.real, Measure.real, hpre,
              ← Measure.map_apply hm_wu measurableSet_Ioi, hlaw_wu]
        _ ≤ 1 / 10000 := gaussian_tail_20_le
  exact hpr0_le

private lemma r_tiny_counterexample_clean :
    ∃ (T : ℕ) (R δ : ℝ) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (M : LinearContextualTS 2 2 T R δ Ω P),
      1 ≤ T ∧ (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV 2 R δ t) ∧
      (∀ ω, tsEmu M T ω) ∧
      (∀ᵐ ω ∂P, P[Set.indicator {ω' | ¬ tsSaturated M T (M.a T ω') ω'} 1 | M.F (T - 1)] ω <
        tsProbP - 1 / (T : ℝ) ^ 2) ∧
      (∀ᵐ ω ∂P, P[fun ω' => tsDelta M T (M.a T ω') ω' | M.F (T - 1)] ω >
        (3 * tsG 2 2 R δ T / tsProbP) * P[fun ω' => tsS M T (M.a T ω') ω' | M.F (T - 1)] ω +
        (2 * tsG 2 2 R δ T) / (tsProbP * (T : ℝ) ^ 2)) ∧
      Integrable (fun ω => tsDelta M T (M.a T ω) ω) P ∧
      Integrable (fun ω => tsS M T (M.a T ω) ω) P := by
  classical
  obtain ⟨T, hT_eq⟩ : ∃ n : ℕ, n = 100000 := ⟨100000, rfl⟩
  obtain ⟨R, hR_eq⟩ : ∃ r : ℝ, r = 1 / 100000 := ⟨1 / 100000, rfl⟩
  obtain ⟨δ, hδ_eq⟩ : ∃ r : ℝ, r = 1 / 2 := ⟨1 / 2, rfl⟩
  obtain ⟨eps, heps_eq⟩ : ∃ r : ℝ, r = 1 / 100 := ⟨1 / 100, rfl⟩
  let u0 : ℝ := Real.sqrt (1 - eps ^ 2)
  let u1 : ℝ := eps
  let u : Fin 2 → ℝ := ![u0, u1]
  have hu_norm : dotProduct u u = 1 := by
    simp only [u, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, u0, u1]
    rw [← pow_two, Real.sq_sqrt (by rw [heps_eq]; norm_num)]; rw [heps_eq]; norm_num
  let Ω := ℕ → Fin 2 → ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : ℕ => stdGaussVec 2)
  let F : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k => ⨆ i ∈ Finset.Icc 1 k, MeasurableSpace.comap (fun ω : Ω => ω i) inferInstance
      mono' := fun i j hij => iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.Icc_subset_Icc_right hij hi) le_rfl
      le' := fun k => iSup₂_le fun i _ => Measurable.comap_le (measurable_pi_apply i) }
  let bFun : ℕ → Fin 2 → Ω → Fin 2 → ℝ := fun t i _ =>
    if t < T then u else if i = 0 then ![0, 1] else ![1, 0]
  let μVec : Fin 2 → ℝ := ![0, 1]
  let rFun : ℕ → Fin 2 → Ω → ℝ := fun t i ω => dotProduct (bFun t i ω) μVec
  let Bmat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((t - 1 : ℕ) : ℝ) • Matrix.vecMulVec u u
  let invSqrtMat : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t =>
    (1 : Matrix (Fin 2) (Fin 2) ℝ) + ((Real.sqrt (t : ℝ))⁻¹ - 1) • Matrix.vecMulVec u u
  obtain ⟨_, hBinv, hinvSqrt_sq⟩ := r_tiny_mat_facts u hu_norm
  have hB_des : ∀ (a : ℕ → Ω → Fin 2) t ω, 1 ≤ t → t ≤ T →
      tsDesignMat bFun a t ω = Bmat t := by
    intro a t ω _ htT
    unfold tsDesignMat Bmat
    congr 1
    have hterm : ∀ τ ∈ Finset.Ico 1 t,
        Matrix.vecMulVec (bFun τ (a τ ω) ω) (bFun τ (a τ ω) ω) = Matrix.vecMulVec u u := by
      intro τ hτ
      have hτT : τ < T := by rw [Finset.mem_Ico] at hτ; omega
      simp [bFun, hτT]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, ← Nat.cast_smul_eq_nsmul ℝ]
  let hatMuVec : ℕ → Fin 2 → ℝ := fun t => (((t - 1 : ℕ) : ℝ) / (t : ℝ) * eps) • u
  have hhat_eq : ∀ (a : ℕ → Ω → Fin 2) t ω, 1 ≤ t → t ≤ T →
      tsMuHat bFun rFun a t ω = hatMuVec t := by
    intro a t ω ht htT
    unfold tsMuHat
    rw [hB_des a t ω ht htT, hBinv t ht]
    have hsum : ∑ τ ∈ Finset.Ico 1 t, (rFun τ (a τ ω) ω) • bFun τ (a τ ω) ω =
        (((t - 1 : ℕ) : ℝ) * eps) • u := by
      have hterm : ∀ τ ∈ Finset.Ico 1 t,
          (rFun τ (a τ ω) ω) • bFun τ (a τ ω) ω = eps • u := by
        intro τ hτ
        have hτT : τ < T := by rw [Finset.mem_Ico] at hτ; omega
        simp [rFun, bFun, hτT, μVec, u, u1, dotProduct, Fin.sum_univ_two]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    rw [hsum]
    have huu : (Matrix.vecMulVec u u).mulVec u = u := by
      ext k; simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two]
      have := hu_norm; simp only [dotProduct, Fin.sum_univ_two] at this
      have huu : u 0 * u 0 + u 1 * u 1 = 1 := this
      calc u k * u 0 * u 0 + u k * u 1 * u 1
          = u k * (u 0 * u 0 + u 1 * u 1) := by ring
        _ = u k := by rw [huu, mul_one]
    ext i
    simp only [hatMuVec, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, huu, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    have hsub : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht, Nat.cast_one]
    rw [hsub]; field_simp [ht_ne]; ring
  let decFun : (Fin 2 → ℝ) → Fin 2 := fun y =>
    if dotProduct ![0, 1] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec y) ≥
       dotProduct ![1, 0] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec y)
    then 0 else 1
  have hdecFun_meas : Measurable decFun := by
    have h1 : Measurable (fun y : Fin 2 → ℝ =>
        dotProduct ![0, 1] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec y)) := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    have h2 : Measurable (fun y : Fin 2 → ℝ =>
        dotProduct ![1, 0] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec y)) := by
      simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; fun_prop
    exact Measurable.ite (measurableSet_le h2 h1) measurable_const measurable_const
  let aFun : ℕ → Ω → Fin 2 := fun t ω => if t < T then 0 else decFun (ω T)
  let F' : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    { seq := fun k => ⨆ i ∈ Finset.Icc 1 (k + 1), MeasurableSpace.comap (fun ω : Ω => ω i) inferInstance
      mono' := fun i j hij => iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.Icc_subset_Icc_right (by omega) hi) le_rfl
      le' := fun k => iSup₂_le fun i _ => Measurable.comap_le (measurable_pi_apply i) }
  let M : LinearContextualTS 2 2 T R δ Ω P :=
    { hd := by norm_num
      hN := by norm_num
      hR := by rw [hR_eq]; norm_num
      hδ0 := by rw [hδ_eq]; norm_num
      hδ1 := by rw [hδ_eq]; norm_num
      F := F
      F' := F'
      hFF' := fun t ht1 _ => by
        refine ⟨iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.Icc_subset_Icc_right (by omega) hi) le_rfl, ?_⟩
        exact iSup₂_le fun i hi => le_iSup₂_of_le i (Finset.Icc_subset_Icc_right (by omega) hi) le_rfl
      μ := μVec
      hμ := by simp [μVec, dotProduct, Fin.sum_univ_two]
      b := bFun
      hb_meas := fun _ _ _ _ => measurable_const
      hb_norm := fun t _ _ i _ => by
        by_cases ht : t < T
        · simp [bFun, ht, hu_norm]
        · fin_cases i <;> simp [bFun, ht, dotProduct, Fin.sum_univ_two]
      r := rFun
      a := aFun
      ha_meas' := fun t ht1 htT => by
        by_cases ht : t < T
        · simp [aFun, ht]
        · have heq : t = T := by omega
          subst t
          have hω : Measurable[F' (T - 1)] (fun ω : Ω => ω T) :=
            Measurable.mono (comap_measurable (fun ω : Ω => ω T))
              (le_iSup₂_of_le T (Finset.mem_Icc.mpr ⟨ht1, by omega⟩) le_rfl) le_rfl
          simpa only [aFun, lt_irrefl, ite_false, Function.comp_def] using hdecFun_meas.comp hω
      hr_obs_meas := fun t ht1 htT => by
        by_cases ht : t < T
        · simp [rFun, bFun, ht]
        · have heq : t = T := by omega
          subst t
          have hω : Measurable[F T] (fun ω : Ω => ω T) :=
            Measurable.mono (comap_measurable (fun ω : Ω => ω T))
              (le_iSup₂_of_le T (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩) le_rfl) le_rfl
          have haM : Measurable[F T] (aFun T) := by
            simpa only [aFun, lt_irrefl, ite_false, Function.comp_def] using hdecFun_meas.comp hω
          have hr_eq : (fun ω => rFun T (aFun T ω) ω) =
              fun ω => if aFun T ω = 0 then (1 : ℝ) else 0 := by
            ext ω; cases h : aFun T ω using Fin.cases with
            | zero => simp [rFun, bFun, μVec, dotProduct, Fin.sum_univ_two]
            | succ j => fin_cases j; simp [rFun, bFun, μVec, dotProduct, Fin.sum_univ_two]
          rw [hr_eq]
          exact Measurable.ite (haM (measurableSet_singleton 0)) measurable_const measurable_const
      hr_obs_meas' := fun t ht1 htT => by
        by_cases ht : t < T
        · simp [rFun, bFun, ht]
        · have heq : t = T := by omega
          subst t
          have hω : Measurable[F' T] (fun ω : Ω => ω T) :=
            Measurable.mono (comap_measurable (fun ω : Ω => ω T))
              (le_iSup₂_of_le T (Finset.mem_Icc.mpr ⟨ht1, by omega⟩) le_rfl) le_rfl
          have haM : Measurable[F' T] (aFun T) := by
            simpa only [aFun, lt_irrefl, ite_false, Function.comp_def] using hdecFun_meas.comp hω
          have hr_eq : (fun ω => rFun T (aFun T ω) ω) =
              fun ω => if aFun T ω = 0 then (1 : ℝ) else 0 := by
            ext ω; cases h : aFun T ω using Fin.cases with
            | zero => simp [rFun, bFun, μVec, dotProduct, Fin.sum_univ_two]
            | succ j => fin_cases j; simp [rFun, bFun, μVec, dotProduct, Fin.sum_univ_two]
          rw [hr_eq]
          exact Measurable.ite (haM (measurableSet_singleton 0)) measurable_const measurable_const
      hr_sg := fun _ _ _ _ => ⟨by simp [rFun], by simp [rFun, condExp_zero]; rfl, fun lam => ⟨by simp [rFun], by
        simp only [rFun, sub_self, mul_zero, Real.exp_zero, condExp_const (F.le _)]
        filter_upwards with ω; exact Real.one_le_exp (by positivity)⟩⟩
      hη_sg := fun _ _ _ => ⟨by simp [rFun], by simp [rFun, condExp_zero]; rfl, fun lam => ⟨by simp [rFun], by
        simp only [rFun, sub_self, mul_zero, Real.exp_zero, condExp_const (F'.le _)]
        filter_upwards with ω; exact Real.one_le_exp (by positivity)⟩⟩
      aStar := fun _ _ => 0
      haStar_meas := fun _ _ _ => measurable_const
      haStar_max := fun t _ _ _ i => by
        by_cases ht : t < T
        · simp [bFun, ht]
        · fin_cases i <;> simp [bFun, ht, μVec, dotProduct, Fin.sum_univ_two]
      hΔ_le_one := fun t _ _ _ i => by
        by_cases ht : t < T
        · simp [bFun, ht]
        · fin_cases i <;> simp [bFun, ht, μVec, dotProduct, Fin.sum_univ_two]
      invSqrt := fun t _ => invSqrtMat t
      hinvSqrt_meas := fun _ _ _ => measurable_const
      hinvSqrt_sq := fun t ht1 ht2 ω => by
        rw [hB_des aFun t ω ht1 ht2]; exact hinvSqrt_sq t ht1
      ζ := fun t ω => ω t
      hζ_meas := fun t ht1 _ =>
        Measurable.mono (comap_measurable (fun ω : Ω => ω t))
          (le_iSup₂_of_le t (Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩) le_rfl) le_rfl
      hζ_law := fun t _ _ =>
        (measurePreserving_eval_infinitePi (fun _ : ℕ => stdGaussVec 2) t).map_eq
      hζ_indep := fun t _ _ => by
        have hi := iIndepFun_infinitePi (P := fun _ : ℕ => stdGaussVec 2)
          (X := fun _ (v : Fin 2 → ℝ) => v) (fun _ => measurable_id)
        have hdisj : Disjoint ({t} : Set ℕ) (Finset.Icc 1 (t - 1) : Set ℕ) := by
          rw [Set.disjoint_singleton_left, Finset.mem_coe, Finset.mem_Icc]; omega
        simpa only [iSup_singleton, Finset.mem_coe] using
          indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi.iIndep hdisj
      v := tsV 2 R δ
      ha_max := fun t _ htT ω i => by
        by_cases ht : t < T
        · simp [bFun, ht]
        · have heq : t = T := by omega
          subst t
          rw [hhat_eq aFun T ω (by rw [hT_eq]; norm_num) le_rfl]
          simp only [bFun, lt_irrefl, ite_false, aFun, decFun]
          by_cases hcmp :
              dotProduct ![0, 1] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec (ω T)) ≥
              dotProduct ![1, 0] (hatMuVec T + tsV 2 R δ T • (invSqrtMat T).mulVec (ω T))
          · rw [if_pos hcmp]; fin_cases i
            · exact le_rfl
            · exact hcmp
          · rw [if_neg hcmp]; fin_cases i
            · exact le_of_not_ge hcmp
            · exact le_rfl }
  -- Compute deterministic values at t = T
  have hS0 : ∀ ω, tsS M T 0 ω = Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2) := by
    intro ω; simp only [M, tsS, symNorm, symQuadForm, bFun, lt_irrefl, ite_false, ite_true]
    rw [hB_des aFun T ω (by rw [hT_eq]; norm_num) le_rfl, hBinv T (by rw [hT_eq]; norm_num)]
    congr 1; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, u, u1, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]; ring
  have hS1 : ∀ ω, tsS M T 1 ω = Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2)) := by
    intro ω
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [M, tsS, symNorm, symQuadForm, bFun, lt_irrefl, ite_false, h10]
    rw [hB_des aFun T ω (by rw [hT_eq]; norm_num) le_rfl, hBinv T (by rw [hT_eq]; norm_num)]
    congr 1; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, u, u0, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero]; rw [← pow_two, Real.sq_sqrt (by rw [heps_eq]; norm_num)]; ring
  have hS0_val : (99994 / 100000 : ℝ) ≤ Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2) ∧
      Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2) ≤ 1 := by
    rw [hT_eq, heps_eq]
    exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
      Real.sqrt_le_one.mpr (by norm_num)⟩
  have hS1_val : (1 / 100 : ℝ) ≤ Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2)) ∧
      Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2)) ≤ 11 / 1000 := by
    rw [hT_eq, heps_eq]
    exact ⟨(Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num),
      (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)⟩
  have hS0_ge : ∀ ω, (99994 / 100000 : ℝ) ≤ tsS M T 0 ω := fun ω => hS0 ω ▸ hS0_val.1
  have hS0_le : ∀ ω, tsS M T 0 ω ≤ 1 := fun ω => hS0 ω ▸ hS0_val.2
  have hS1_le : ∀ ω, tsS M T 1 ω ≤ 11 / 1000 := fun ω => hS1 ω ▸ hS1_val.2
  have hS1_ge : ∀ ω, (1 / 100 : ℝ) ≤ tsS M T 1 ω := fun ω => hS1 ω ▸ hS1_val.1
  obtain ⟨_, hv_ub, hell_lb, _, hg_ub⟩ := r_tiny_num_bounds hT_eq hR_eq hδ_eq
  have hEmu : ∀ ω, tsEmu M T ω := by
    intro ω i
    rw [show tsMuHat M.b M.r M.a T ω = hatMuVec T from hhat_eq aFun T ω (by rw [hT_eq]; norm_num) le_rfl]
    fin_cases i
    · have := hS0_ge ω
      simp only [M, bFun, lt_irrefl, ite_false, ite_true, Fin.isValue, Fin.zero_eta,
        μVec, hatMuVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        u, u0, u1, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]
      have hlb : (99994 / 100000 : ℝ) ≤ tsS M T 0 ω := by assumption
      have hval' : |(((T - 1 : ℕ) : ℝ) / (T : ℝ) * eps * eps) - 1| ≤ 99991 / 100000 := by
        rw [abs_le]; constructor <;> (rw [hT_eq, heps_eq]; norm_num)
      exact le_trans hval' (le_trans (by norm_num : (99991 / 100000 : ℝ) ≤ 1 * (99994 / 100000))
        (mul_le_mul hell_lb hlb (by norm_num) (by linarith)))
    · have := hS1_ge ω
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [M, bFun, lt_irrefl, ite_false, h10, Fin.isValue, Fin.mk_one,
        μVec, hatMuVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        u, u0, u1, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul,
        zero_add, add_zero, sub_zero]
      have hu0_le : u0 ≤ 1 := by simp only [u0]; rw [Real.sqrt_le_one]; rw [heps_eq]; norm_num
      have hval : |(((T - 1 : ℕ) : ℝ) / (T : ℝ) * eps * Real.sqrt (1 - eps ^ 2))| ≤ 1 / 100 := by
        rw [abs_of_nonneg (by rw [hT_eq, heps_eq]; positivity)]
        have hrat : (((T - 1 : ℕ) : ℝ) / (T : ℝ)) ≤ 1 := by rw [hT_eq]; norm_num
        have hrat_nn : 0 ≤ (((T - 1 : ℕ) : ℝ) / (T : ℝ)) := by rw [hT_eq]; norm_num
        have hsq_nn : 0 ≤ Real.sqrt (1 - eps ^ 2) := Real.sqrt_nonneg _
        have hsq_le : Real.sqrt (1 - eps ^ 2) ≤ 1 := hu0_le
        rw [heps_eq] at hsq_nn hsq_le ⊢
        calc (((T - 1 : ℕ) : ℝ) / (T : ℝ) * (1 / 100)) * Real.sqrt (1 - (1 / 100) ^ 2)
            ≤ (1 * (1 / 100)) * 1 := mul_le_mul (by linarith) hsq_le hsq_nn (by norm_num)
          _ = 1 / 100 := by norm_num
      have hlb : (1 / 100 : ℝ) ≤ tsS M T 1 ω := by assumption
      exact le_trans hval (le_trans (by norm_num : (1 / 100 : ℝ) ≤ 1 * (1 / 100))
        (mul_le_mul hell_lb hlb (by norm_num) (by linarith)))
  have hsat1 : ∀ ω, tsSaturated M T 1 ω := by
    intro ω; unfold tsSaturated
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hD1 : tsDelta M T 1 ω = 1 := by
      simp [M, tsDelta, bFun, μVec, dotProduct, Fin.sum_univ_two, h10]
    rw [hD1]; have := hS1_le ω; have := hg_ub; have := Real.sqrt_nonneg (4 * ((2 : ℕ) : ℝ) * Real.log (T : ℝ)); linarith [mul_le_mul hg_ub.le (hS1_le ω) (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 103 / 100)]
  have hnot_sat0 : ∀ ω, ¬ tsSaturated M T 0 ω := by
    intro ω; unfold tsSaturated
    have hD0 : tsDelta M T 0 ω = 0 := by simp [M, tsDelta]
    rw [hD0]; push_neg
    exact mul_nonneg (by
      unfold tsG
      have h1 : 0 ≤ min (Real.sqrt (4 * ((2 : ℕ) : ℝ) * Real.log (T : ℝ)))
          (Real.sqrt (4 * Real.log ((T : ℝ) * ((2 : ℕ) : ℝ)))) * tsV 2 R δ T :=
        mul_nonneg (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by unfold tsV; positivity)
      linarith [hell_lb])
      (Real.sqrt_nonneg _)
  -- Upper bound P(a(T) = 0) via Gaussian tail of a single unit direction!
  have hpr0_le : P.real {ω | aFun T ω = 0} ≤ 1 / 10000 :=
    r_tiny_hpr0_bound hT_eq hR_eq hδ_eq heps_eq hv_ub hBinv hinvSqrt_sq
  -- Show conditional expectations given F (T-1) equal unconditional expectations (by indep from F (T-1))!
  have haT_indep : Indep (MeasurableSpace.comap (fun ω : Ω => ω T) inferInstance) (F (T - 1)) P := by
    have hi := iIndepFun_infinitePi (P := fun _ : ℕ => stdGaussVec 2)
      (X := fun _ (v : Fin 2 → ℝ) => v) (fun _ => measurable_id)
    have hdisj : Disjoint ({T} : Set ℕ) (Finset.Icc 1 (T - 1) : Set ℕ) := by
      rw [Set.disjoint_singleton_left, Finset.mem_coe, Finset.mem_Icc]; rw [hT_eq]; omega
    simpa only [iSup_singleton, Finset.mem_coe] using
      indep_iSup_of_disjoint (fun i => (measurable_pi_apply i).comap_le) hi.iIndep hdisj
  have ha_indep_fn : ∀ (g : Fin 2 → ℝ),
      P[fun ω => g (aFun T ω) | M.F (T - 1)] =ᵐ[P] fun _ => ∫ ω, g (aFun T ω) ∂P := by
    intro g
    have hmeas_aT : Measurable (aFun T) := by
      simpa only [aFun, lt_irrefl, ite_false, Function.comp_def] using hdecFun_meas.comp (measurable_pi_apply T)
    have hga_indep : Indep (MeasurableSpace.comap (fun ω => g (aFun T ω)) inferInstance)
        (F (T - 1)) P := by
      refine indep_of_indep_of_le_left haT_indep ?_
      rintro s ⟨u, hu, rfl⟩
      refine ⟨(g ∘ decFun) ⁻¹' u, (Measurable.of_discrete.comp hdecFun_meas) hu, ?_⟩
      ext ω; simp [aFun]
    have hga_meas : Measurable (fun ω => g (aFun T ω)) := Measurable.of_discrete.comp hmeas_aT
    have hga_int : Integrable (fun ω => g (aFun T ω)) P := by
      apply (integrable_const (max |g 0| |g 1|)).mono' hga_meas.aestronglyMeasurable
      filter_upwards with ω
      cases h : aFun T ω using Fin.cases with
      | zero => simp [Real.norm_eq_abs]
      | succ j => fin_cases j; simp [Real.norm_eq_abs]
    exact condExp_indep_eq (Measurable.comap_le hga_meas) (F.le (T - 1))
      (comap_measurable (fun ω => g (aFun T ω))).stronglyMeasurable hga_indep
  have hmeas_a0 : MeasurableSet {ω : Ω | aFun T ω = 0} :=
    (show Measurable (aFun T) by
      simpa only [aFun, lt_irrefl, ite_false, Function.comp_def] using hdecFun_meas.comp (measurable_pi_apply T))
      (measurableSet_singleton 0)
  have hp_gt : (1 / 100 : ℝ) < tsProbP := tsProbP_bounds.1
  have hp_lt : tsProbP > 1 / 20 := tsProbP_bounds.2
  have hp_ub : tsProbP > 5 / 100 := by norm_num at hp_lt ⊢; exact hp_lt
  have hce_unsat : P[Set.indicator {ω' | ¬ tsSaturated M T (M.a T ω') ω'} 1 | M.F (T - 1)] =ᵐ[P]
      fun _ => P.real {ω | aFun T ω = 0} := by
    have heq : Set.indicator {ω' : Ω | ¬ tsSaturated M T (M.a T ω') ω'} (1 : Ω → ℝ) =
        fun ω' => (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) (aFun T ω') := by
      ext ω'
      change Set.indicator {ω'' : Ω | ¬ tsSaturated M T (aFun T ω'') ω''} (1 : Ω → ℝ) ω' =
        (if aFun T ω' = 0 then (1 : ℝ) else 0)
      have hcases : aFun T ω' = 0 ∨ aFun T ω' = 1 := by
        generalize aFun T ω' = x; fin_cases x <;> simp
      rcases hcases with h | h
      · simp only [Set.indicator_apply, Set.mem_setOf_eq, h, hnot_sat0 ω', not_false_eq_true,
          ite_true, Pi.one_apply]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [Set.indicator_apply, Set.mem_setOf_eq, h, hsat1 ω', not_true_eq_false,
          h10, ite_false]
    rw [heq]
    filter_upwards [ha_indep_fn (fun i => if i = 0 then 1 else 0)] with ω hω
    rw [hω]
    have : (fun ω' => if aFun T ω' = 0 then (1 : ℝ) else 0) =
        Set.indicator {ω' | aFun T ω' = 0} (1 : Ω → ℝ) := by
      ext ω'; by_cases h : aFun T ω' = 0 <;> simp [h]
    rw [this, integral_indicator_one hmeas_a0]
  have hce_del : P[fun ω' => tsDelta M T (M.a T ω') ω' | M.F (T - 1)] =ᵐ[P]
      fun _ => 1 - P.real {ω | aFun T ω = 0} := by
    have heq : (fun ω' => tsDelta M T (M.a T ω') ω') =
        fun ω' => (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1) (aFun T ω') := by
      ext ω'
      change tsDelta M T (aFun T ω') ω' = if aFun T ω' = 0 then (0 : ℝ) else 1
      have hcases : aFun T ω' = 0 ∨ aFun T ω' = 1 := by
        generalize aFun T ω' = x; fin_cases x <;> simp
      rcases hcases with h | h
      · rw [h, if_pos rfl]; unfold tsDelta; ring
      · rw [h, if_neg (by decide : (1 : Fin 2) ≠ 0)]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [M, tsDelta, bFun, lt_irrefl, ite_false, ite_true, h10, μVec, dotProduct,
          Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one,
          zero_add, add_zero, sub_zero]
    rw [heq]
    filter_upwards [ha_indep_fn (fun i => if i = 0 then 0 else 1)] with ω hω
    rw [hω]
    have hsplit : (fun ω' => if aFun T ω' = 0 then (0 : ℝ) else 1) =
        fun ω' => 1 - Set.indicator {ω'' | aFun T ω'' = 0} (1 : Ω → ℝ) ω' := by
      ext ω'; by_cases h : aFun T ω' = 0 <;> simp [h]
    have h1i : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const 1
    have h2i : Integrable (Set.indicator {ω'' : Ω | aFun T ω'' = 0} (1 : Ω → ℝ)) P := h1i.indicator hmeas_a0
    rw [hsplit, integral_sub h1i h2i, integral_const, integral_indicator_one hmeas_a0]
    simp
  have hce_S : P[fun ω' => tsS M T (M.a T ω') ω' | M.F (T - 1)] =ᵐ[P]
      fun _ => P.real {ω | aFun T ω = 0} * Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2) +
               (1 - P.real {ω | aFun T ω = 0}) *
                 Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2)) := by
    let s0 := Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2)
    let s1 := Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2))
    have heq : (fun ω' => tsS M T (M.a T ω') ω') =
        fun ω' => (fun i : Fin 2 => if i = 0 then s0 else s1) (aFun T ω') := by
      ext ω'
      change tsS M T (aFun T ω') ω' = _
      have hcases : aFun T ω' = 0 ∨ aFun T ω' = 1 := by
        generalize aFun T ω' = x; fin_cases x <;> simp
      rcases hcases with h | h
      · rw [h]; dsimp only; rw [if_pos rfl]; exact hS0 ω'
      · rw [h]; dsimp only; rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]; exact hS1 ω'
    rw [heq]
    filter_upwards [ha_indep_fn (fun i => if i = 0 then s0 else s1)] with ω hω
    rw [hω]
    have hsplit : (fun ω' => if aFun T ω' = 0 then s0 else s1) =
        fun ω' => s1 + (s0 - s1) * Set.indicator {ω'' | aFun T ω'' = 0} (1 : Ω → ℝ) ω' := by
      ext ω'; by_cases h : aFun T ω' = 0 <;> simp [h]
    have h1i : Integrable (fun _ : Ω => s1) P := integrable_const s1
    have h2i : Integrable (fun ω' : Ω => (s0 - s1) * Set.indicator {ω'' : Ω | aFun T ω'' = 0} (1 : Ω → ℝ) ω') P :=
      ((integrable_const (1 : ℝ)).indicator hmeas_a0).const_mul (s0 - s1)
    rw [hsplit, integral_add h1i h2i, integral_const, integral_const_mul, integral_indicator_one hmeas_a0]
    simp; ring
  have hhint_d : Integrable (fun ω => tsDelta M T (M.a T ω) ω) P := by
    have hD0 : ∀ ω, tsDelta M T 0 ω = 0 := fun ω => by unfold tsDelta; ring
    have hD1 : ∀ ω, tsDelta M T 1 ω = 1 := fun ω => by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [M, tsDelta, bFun, μVec, dotProduct, Fin.sum_univ_two, h10]
    have heq : (fun ω => tsDelta M T (M.a T ω) ω) =
        fun ω => if aFun T ω = 0 then (0 : ℝ) else 1 := by
      ext ω
      change tsDelta M T (aFun T ω) ω = if aFun T ω = 0 then (0 : ℝ) else 1
      have hcases : aFun T ω = 0 ∨ aFun T ω = 1 := by
        generalize aFun T ω = x; fin_cases x <;> simp
      rcases hcases with h | h
      · rw [h]; simp [hD0 ω]
      · rw [h]; simp [hD1 ω]
    rw [heq]
    exact (integrable_const (1 : ℝ)).mono'
      (Measurable.ite hmeas_a0 measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by split_ifs <;> norm_num)
  have hhint_s : Integrable (fun ω => tsS M T (M.a T ω) ω) P := by
    have heq : (fun ω => tsS M T (M.a T ω) ω) =
        fun ω => if aFun T ω = 0 then Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2)
                 else Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2)) := by
      ext ω
      change tsS M T (aFun T ω) ω = _
      have hcases : aFun T ω = 0 ∨ aFun T ω = 1 := by
        generalize aFun T ω = x; fin_cases x <;> simp
      rcases hcases with h | h
      · rw [h, if_pos rfl]; exact hS0 ω
      · rw [h, if_neg (by decide : (1 : Fin 2) ≠ 0)]; exact hS1 ω
    rw [heq]
    exact (integrable_const (2 : ℝ)).mono'
      (Measurable.ite hmeas_a0 measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        split_ifs <;> rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] <;>
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [hT_eq, heps_eq]; norm_num⟩)
  refine ⟨T, R, δ, Ω, inferInstance, P, inferInstance, M, by rw [hT_eq]; norm_num,
    fun _ _ _ => rfl, hEmu, ?_, ?_, hhint_d, hhint_s⟩
  · filter_upwards [hce_unsat] with ω hω
    rw [hω]
    have : 1 / (T : ℝ) ^ 2 < 1 / 1000 := by rw [hT_eq]; norm_num
    linarith
  · filter_upwards [hce_del, hce_S] with ω hωd hωs
    rw [hωd, hωs]
    have hs0_b : Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; rw [hT_eq, heps_eq]; norm_num
    have hs1_b : Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2)) ≤ 11 / 1000 := by
      rw [Real.sqrt_le_left (by norm_num)]; rw [hT_eq, heps_eq]; norm_num
    have hES_le : P.real {ω | aFun T ω = 0} *
        Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2) +
        (1 - P.real {ω | aFun T ω = 0}) *
        Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2)) ≤ 12 / 1000 := by
      have hp0 : 0 ≤ P.real {ω | aFun T ω = 0} := measureReal_nonneg
      nlinarith [Real.sqrt_nonneg (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2),
        Real.sqrt_nonneg (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2))]
    have hcoeff : 3 * tsG 2 2 R δ T / tsProbP < 65 := by
      rw [div_lt_iff₀ (by unfold tsProbP; positivity)]; nlinarith
    have htail : (2 * tsG 2 2 R δ T) / (tsProbP * (T : ℝ) ^ 2) < 1 / 1000 := by
      rw [div_lt_iff₀ (by unfold tsProbP; rw [hT_eq]; positivity)]
      have hT2 : (T : ℝ) ^ 2 = 10 ^ 10 := by rw [hT_eq]; norm_num
      rw [hT2]; nlinarith
    nlinarith [show 0 ≤ P.real {ω | aFun T ω = 0} *
        Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * eps ^ 2) +
        (1 - P.real {ω | aFun T ω = 0}) *
        Real.sqrt (1 - (((T - 1 : ℕ) : ℝ) / (T : ℝ)) * (1 - eps ^ 2)) by
      have hp0 : 0 ≤ P.real {ω | aFun T ω = 0} := measureReal_nonneg
      have hp1 : P.real {ω | aFun T ω = 0} ≤ 1 := measureReal_le_one
      positivity]

theorem refute_claim_4 : ¬ claim_4 := by
  intro h
  rcases r_tiny_counterexample_clean with ⟨T, R, δ, Ω, _, P, _, M, hT, hv, hEmu, hlt, _, _, _⟩
  have hclaim := h 2 2 T R δ Ω P M hv T hT le_rfl
  rcases (hclaim.and hlt).exists with ⟨ω, h1, h2⟩
  linarith [h1 (hEmu ω)]

theorem refute_claim_5 : ¬ claim_5 := by
  intro h
  rcases r_tiny_counterexample_clean with ⟨T, R, δ, Ω, _, P, _, M, hT, hv, hEmu, _, hgt, _, _⟩
  have hclaim := h 2 2 T R δ Ω P M hv T hT le_rfl
  rcases (hclaim.and hgt).exists with ⟨ω, h1, h2⟩
  linarith [h1 (hEmu ω)]

theorem refute_claim_6 : ¬ claim_6 := by
  intro h
  rcases r_tiny_counterexample_clean with ⟨T, R, δ, Ω, _, P, _, M, hT, hv, hEmu, _, hgt, hint_d, hint_s⟩
  have hsup := (h 2 2 T R δ Ω P M hv).2.2 T hT le_rfl
  have hdiff : (fun ω => tsY M T ω - tsY M (T - 1) ω) = fun ω => tsX M T ω := by
    ext ω; unfold tsY
    rw [show Finset.Icc 1 T = insert T (Finset.Icc 1 (T - 1)) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp [Finset.mem_Icc]; omega)]; ring
  rw [hdiff] at hsup
  have hX_eq : (fun ω => tsX M T ω) = fun ω =>
      tsDelta M T (M.a T ω) ω -
      (3 * tsG 2 2 R δ T / tsProbP) * tsS M T (M.a T ω) ω -
      (2 * tsG 2 2 R δ T) / (tsProbP * (T : ℝ) ^ 2) := by
    ext ω; simp [tsX, tsRegretPrime, tsRegret, hEmu ω]
  rw [hX_eq] at hsup
  have hlin1 := condExp_sub (hint_d.sub (hint_s.const_mul (3 * tsG 2 2 R δ T / tsProbP)))
    (integrable_const ((2 * tsG 2 2 R δ T) / (tsProbP * (T : ℝ) ^ 2))) (M.F (T - 1))
  have hlin2 := condExp_sub hint_d (hint_s.const_mul (3 * tsG 2 2 R δ T / tsProbP)) (M.F (T - 1))
  have hlin3 : P[fun ω => (3 * tsG 2 2 R δ T / tsProbP) * tsS M T (M.a T ω) ω | M.F (T - 1)] =ᵐ[P]
      fun ω => (3 * tsG 2 2 R δ T / tsProbP) * P[fun ω' => tsS M T (M.a T ω') ω' | M.F (T - 1)] ω := by
    have hsm := condExp_smul (3 * tsG 2 2 R δ T / tsProbP)
      (fun ω => tsS M T (M.a T ω) ω) (M.F (T - 1)) (μ := P)
    change P[(3 * tsG 2 2 R δ T / tsProbP) • (fun ω => tsS M T (M.a T ω) ω) | M.F (T - 1)] =ᵐ[P] _
    filter_upwards [hsm] with ω hω
    simpa only [Pi.smul_apply, smul_eq_mul] using hω
  rw [condExp_const (M.F.le (T - 1))] at hlin1
  have hcomb := (((hsup.and hlin1).and hlin2).and hlin3).and hgt
  rcases hcomb.exists with ⟨ω, ⟨⟨⟨hs, h1⟩, h2⟩, h3⟩, hg⟩
  simp only [Pi.sub_apply, Pi.zero_apply] at hs h1 h2
  have h1' : P[fun ω => tsDelta M T (M.a T ω) ω -
      (3 * tsG 2 2 R δ T / tsProbP) * tsS M T (M.a T ω) ω -
      (2 * tsG 2 2 R δ T) / (tsProbP * (T : ℝ) ^ 2) | M.F (T - 1)] ω =
      P[fun ω => tsDelta M T (M.a T ω) ω -
      (3 * tsG 2 2 R δ T / tsProbP) * tsS M T (M.a T ω) ω | M.F (T - 1)] ω -
      (2 * tsG 2 2 R δ T) / (tsProbP * (T : ℝ) ^ 2) := h1
  have h2' : P[fun ω => tsDelta M T (M.a T ω) ω -
      (3 * tsG 2 2 R δ T / tsProbP) * tsS M T (M.a T ω) ω | M.F (T - 1)] ω =
      P[fun ω => tsDelta M T (M.a T ω) ω | M.F (T - 1)] ω -
      (3 * tsG 2 2 R δ T / tsProbP) * P[fun ω' => tsS M T (M.a T ω') ω' | M.F (T - 1)] ω :=
    h2.trans (by rw [h3])
  linarith

-- ============================================================
-- Part 10: Complete proof of claim_1 (Theorem 1, th:dep)
-- ============================================================

private lemma designMat_isHermitian {d N : ℕ} {Ω : Type}
    (b : ℕ → Fin N → Ω → Fin d → ℝ) (a : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) :
    (tsDesignMat b a t ω).IsHermitian := by
  unfold tsDesignMat
  exact Matrix.isHermitian_one.add
    (Finset.sum_induction _ (fun (M : Matrix (Fin d) (Fin d) ℝ) => M.IsHermitian)
      (fun _ _ => Matrix.IsHermitian.add) Matrix.isHermitian_zero
      (fun τ _ => isHermitian_vecMulVec_self' _))

private lemma designMat_quadForm_ge {d N : ℕ} {Ω : Type}
    (b : ℕ → Fin N → Ω → Fin d → ℝ) (a : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) (v : Fin d → ℝ) :
    dotProduct v v ≤ symQuadForm (tsDesignMat b a t ω) v := by
  unfold symQuadForm tsDesignMat
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
  have hnn : 0 ≤ ∑ τ ∈ Finset.Ico 1 t,
      dotProduct v ((Matrix.vecMulVec (b τ (a τ ω) ω) (b τ (a τ ω) ω)).mulVec v) := by
    apply Finset.sum_nonneg; intro τ _
    have hsq : dotProduct v ((Matrix.vecMulVec (b τ (a τ ω) ω) (b τ (a τ ω) ω)).mulVec v) =
        (dotProduct v (b τ (a τ ω) ω)) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, pow_two]
      calc ∑ i, v i * ∑ j, b τ (a τ ω) ω i * b τ (a τ ω) ω j * v j
          = ∑ i, (v i * b τ (a τ ω) ω i) * ∑ j, v j * b τ (a τ ω) ω j := by
              congr 1; ext i; rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext j; ring
        _ = (∑ i, v i * b τ (a τ ω) ω i) * ∑ j, v j * b τ (a τ ω) ω j := by
              rw [← Finset.sum_mul]
    rw [hsq]; positivity
  linarith

private lemma designMat_posDef {d N : ℕ} {Ω : Type}
    (b : ℕ → Fin N → Ω → Fin d → ℝ) (a : ℕ → Ω → Fin N) (t : ℕ) (ω : Ω) :
    (tsDesignMat b a t ω).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨designMat_isHermitian b a t ω, fun x hx => ?_⟩
  have hge := designMat_quadForm_ge b a t ω x
  have hpos : 0 < dotProduct x x := by
    have : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
    rcases this with ⟨i, hi⟩
    calc (0 : ℝ) < x i * x i := mul_self_pos.mpr hi
      _ ≤ ∑ j : Fin d, x j * x j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  simpa [star, symQuadForm] using lt_of_lt_of_le hpos hge

private lemma posDef_ge_one_inv_quadForm_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (hge : ∀ v : Fin d → ℝ, dotProduct v v ≤ symQuadForm A v) (v : Fin d → ℝ) :
    0 ≤ symQuadForm A⁻¹ v ∧ symQuadForm A⁻¹ v ≤ dotProduct v v := by
  let y := A⁻¹.mulVec v
  have hAy : A.mulVec y = v := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hy_le : dotProduct y y ≤ dotProduct v y := by
    have := hge y; rw [symQuadForm, hAy, dotProduct_comm y v] at this; exact this
  have hnn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have h0 : 0 ≤ symQuadForm A⁻¹ v := le_trans hnn hy_le
  have hcs : (dotProduct v y) ^ 2 ≤ dotProduct v v * dotProduct y y := by
    simpa [dotProduct, pow_two] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) v y
  have hv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  refine ⟨h0, ?_⟩
  change dotProduct v y ≤ dotProduct v v
  by_cases hvy : dotProduct v y = 0
  · linarith
  · have hpos : 0 < dotProduct v y := lt_of_le_of_ne h0 (Ne.symm hvy)
    have hmul : (dotProduct v y) ^ 2 ≤ dotProduct v v * dotProduct v y :=
      le_trans hcs (mul_le_mul_of_nonneg_left hy_le hv_nn)
    nlinarith

private lemma posDef_inv_isHermitian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    A⁻¹.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv]
  congr 1; exact (Matrix.conjTranspose_eq_transpose_of_trivial (A := A)).symm.trans hA.isHermitian

private lemma posDef_inv_posDef {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    A⁻¹.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨posDef_inv_isHermitian hA, fun x hx => ?_⟩
  let y := A⁻¹.mulVec x
  have hAy : A.mulVec y = x := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hy_ne : y ≠ 0 := by intro h0; rw [h0, Matrix.mulVec_zero] at hAy; exact hx hAy.symm
  simpa [star, hAy, y, dotProduct_comm] using hA.dotProduct_mulVec_pos hy_ne

private lemma posDef_cauchy_schwarz {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x y : Fin d → ℝ) :
    |dotProduct x (A.mulVec y)| ≤ symNorm A x * symNorm A y := by
  have hsym : ∀ u w : Fin d → ℝ, dotProduct u (A.mulVec w) = dotProduct w (A.mulVec u) := by
    intro u w
    have ht : Aᵀ = A := (Matrix.conjTranspose_eq_transpose_of_trivial (A := A)).symm.trans hA.isHermitian
    calc dotProduct u (A.mulVec w) = dotProduct (Aᵀ.mulVec u) w := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct w (A.mulVec u) := by rw [ht, dotProduct_comm]
  have hquad : ∀ s : ℝ, 0 ≤ symQuadForm A x + 2 * s * dotProduct x (A.mulVec y) +
      s ^ 2 * symQuadForm A y := by
    intro s
    have hq : 0 ≤ symQuadForm A (x + s • y) := by
      by_cases h0 : x + s • y = 0
      · simp [symQuadForm, h0]
      · exact (hA.dotProduct_mulVec_pos h0).le
    simp only [symQuadForm, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym y x] at hq
    unfold symQuadForm; linarith
  have hnx : 0 ≤ symQuadForm A x := by simpa using hquad 0
  have hny : 0 ≤ symQuadForm A y := by
    by_cases hy : y = 0
    · simp [symQuadForm, hy]
    · exact (hA.dotProduct_mulVec_pos hy).le
  have hdisc : (dotProduct x (A.mulVec y)) ^ 2 ≤ symQuadForm A x * symQuadForm A y := by
    by_cases hy : symQuadForm A y = 0
    · have hy0 : y = 0 := by by_contra hne; exact (by simpa [symQuadForm] using hA.dotProduct_mulVec_pos hne : 0 < symQuadForm A y).ne' hy
      simp [symQuadForm, hy0]
    · have hypos : 0 < symQuadForm A y := lt_of_le_of_ne hny (Ne.symm hy)
      have hmul := mul_le_mul_of_nonneg_right
        (hquad (-(dotProduct x (A.mulVec y) / symQuadForm A y))) hypos.le
      have hrew : (symQuadForm A x +
          2 * -(dotProduct x (A.mulVec y) / symQuadForm A y) * dotProduct x (A.mulVec y) +
          (-(dotProduct x (A.mulVec y) / symQuadForm A y)) ^ 2 * symQuadForm A y) *
          symQuadForm A y =
          symQuadForm A x * symQuadForm A y - (dotProduct x (A.mulVec y)) ^ 2 := by
        field_simp [hypos.ne']; ring
      linarith
  rw [← Real.sqrt_sq_eq_abs]; unfold symNorm; rw [← Real.sqrt_mul hnx]
  exact Real.sqrt_le_sqrt hdisc

private lemma posDef_triangle {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x y : Fin d → ℝ) :
    symNorm A (x + y) ≤ symNorm A x + symNorm A y := by
  have hsym : dotProduct y (A.mulVec x) = dotProduct x (A.mulVec y) := by
    have ht : Aᵀ = A := (Matrix.conjTranspose_eq_transpose_of_trivial (A := A)).symm.trans hA.isHermitian
    calc dotProduct y (A.mulVec x) = dotProduct (Aᵀ.mulVec y) x := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = dotProduct x (A.mulVec y) := by rw [ht, dotProduct_comm]
  have hnn : ∀ u : Fin d → ℝ, 0 ≤ symQuadForm A u := fun u => by
    by_cases h0 : u = 0
    · simp [symQuadForm, h0]
    · exact (hA.dotProduct_mulVec_pos h0).le
  have hcs := posDef_cauchy_schwarz hA x y
  unfold symNorm
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  rw [add_sq, Real.sq_sqrt (hnn x), Real.sq_sqrt (hnn y)]
  simp only [symQuadForm, Matrix.mulVec_add, add_dotProduct, dotProduct_add, hsym]
  simp only [symNorm, symQuadForm] at hcs ⊢
  linarith [le_abs_self (dotProduct x (A.mulVec y))]

private lemma det_one_add_vecMulVec {d : ℕ} (u v : Fin d → ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec u v).det = 1 + dotProduct v u := by
  let C : Matrix (Fin d) (Fin 1) ℝ := Matrix.of (fun i _ => u i)
  let R : Matrix (Fin 1) (Fin d) ℝ := Matrix.of (fun _ j => v j)
  have hCR : C * R = Matrix.vecMulVec u v := by
    ext i j; simp [C, R, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hRC : R * C = Matrix.of (fun _ _ => dotProduct v u) := by
    ext i j; simp [C, R, Matrix.mul_apply, dotProduct]
  rw [← hCR, Matrix.det_one_add_mul_comm, hRC]
  simp [Matrix.det_fin_one, add_comm]

private lemma posDef_det_rank_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef)
    (x : Fin d → ℝ) :
    (A + Matrix.vecMulVec x x).det = A.det * (1 + dotProduct x (A⁻¹.mulVec x)) := by
  have hfac : A + Matrix.vecMulVec x x =
      A * ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.vecMulVec (A⁻¹.mulVec x) x) := by
    rw [mul_add, mul_one]; congr 1; ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc x i * x j = (A.mulVec (A⁻¹.mulVec x)) i * x j := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA.det_pos.ne'.isUnit,
              Matrix.one_mulVec]
      _ = ∑ k, A i k * ((A⁻¹.mulVec x) k * x j) := by
            change (∑ k, A i k * (A⁻¹.mulVec x) k) * x j = _
            rw [Finset.sum_mul]; congr 1; ext k; ring
  rw [hfac, Matrix.det_mul, det_one_add_vecMulVec]

private lemma log_one_add_ge_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / 2 ≤ Real.log (1 + u) := by
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => Real.log (1 + s) - s / 2) (1 / (1 + x) - 1 / 2) x := by
    intro x hx
    have hpos : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + x)) x := by
      simpa [one_div] using ((hasDerivAt_id x).const_add 1).log hpos.ne'
    have h2 : HasDerivAt (fun s => s / 2) (1 / 2) x := by
      simpa using (hasDerivAt_id x).div_const 2
    exact h1.sub h2
  have hmono : MonotoneOn (fun s => Real.log (1 + s) - s / 2) (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · intro x hx; exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx; exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hxm := interior_subset hx
      rw [(hderiv x hxm).deriv]
      have hpos : (0 : ℝ) < 1 + x := by linarith [hxm.1]
      have hle2 : 1 + x ≤ 2 := by linarith [hxm.2]
      linarith [one_div_le_one_div_of_le hpos hle2]
  have := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
  simp at this; linarith

private lemma posDef_det_le_trace_div_pow {d : ℕ} (hd : 1 ≤ d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) :
    A.det ≤ (A.trace / (d : ℝ)) ^ d := by
  have hdet : A.det = ∏ j : Fin d, hA.isHermitian.eigenvalues j := by
    simpa using hA.isHermitian.det_eq_prod_eigenvalues
  have htr : A.trace = ∑ j : Fin d, hA.isHermitian.eigenvalues j :=
    hA.isHermitian.trace_eq_sum_eigenvalues
  have hpos : ∀ j : Fin d, 0 ≤ hA.isHermitian.eigenvalues j := fun j => (hA.eigenvalues_pos j).le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have ham := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin d))
    (fun _ => (d : ℝ)⁻¹) (fun j => hA.isHermitian.eigenvalues j)
    (fun _ _ => by positivity)
    (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hd_pos.ne'])
    (fun j _ => hpos j)
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => Real.rpow_nonneg (hpos j) _) ham d
  have hlhs : (∏ j : Fin d, hA.isHermitian.eigenvalues j ^ (d : ℝ)⁻¹) ^ d = A.det := by
    rw [hdet, ← Finset.prod_pow]; congr 1; ext j
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hpos j), inv_mul_cancel₀ hd_pos.ne', Real.rpow_one]
  have hrhs : (∑ j : Fin d, (d : ℝ)⁻¹ * hA.isHermitian.eigenvalues j) ^ d = (A.trace / (d : ℝ)) ^ d := by
    rw [← Finset.mul_sum, ← htr, inv_mul_eq_div]
  linarith

private lemma elliptical_potential_sq_bound {d N T : ℕ} (hd : 1 ≤ d)
    (b : ℕ → Fin N → Fin d → ℝ) (a : ℕ → Fin N)
    (hb : ∀ t, 1 ≤ t → t ≤ T → dotProduct (b t (a t)) (b t (a t)) ≤ 1) :
    let B : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t =>
      (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ τ ∈ Finset.Ico 1 t, Matrix.vecMulVec (b τ (a τ)) (b τ (a τ))
    ∑ t ∈ Finset.Icc 1 T, (symNorm (B t)⁻¹ (b t (a t))) ^ 2 ≤
      2 * (d : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ)) := by
  intro B
  have hB_pd : ∀ t : ℕ, (B t).PosDef := fun t =>
    designMat_posDef (fun τ i (_ : Unit) => b τ i) (fun τ _ => a τ) t ()
  have hB_ge : ∀ t : ℕ, ∀ v : Fin d → ℝ, dotProduct v v ≤ symQuadForm (B t) v := fun t v =>
    designMat_quadForm_ge (fun τ i (_ : Unit) => b τ i) (fun τ _ => a τ) t () v
  have hprod_det : ∀ k : ℕ, ∏ t ∈ Finset.Icc 1 k, (1 + symQuadForm (B t)⁻¹ (b t (a t))) =
      (B (k + 1)).det := by
    intro k
    induction k with
    | zero => simp [B]
    | succ m ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih]
      have hsucc : B (m + 1 + 1) = B (m + 1) + Matrix.vecMulVec (b (m + 1) (a (m + 1)))
          (b (m + 1) (a (m + 1))) := by
        dsimp only [B]
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), add_assoc]
      rw [hsucc, posDef_det_rank_one (hB_pd (m + 1))]; rfl
  have hstep : ∑ t ∈ Finset.Icc 1 T, (symNorm (B t)⁻¹ (b t (a t))) ^ 2 ≤
      2 * ∑ t ∈ Finset.Icc 1 T, Real.log (1 + symQuadForm (B t)⁻¹ (b t (a t))) := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro t ht
    have hbd := posDef_ge_one_inv_quadForm_le (hB_pd t) (hB_ge t) (b t (a t))
    have hle1 : symQuadForm (B t)⁻¹ (b t (a t)) ≤ 1 :=
      le_trans hbd.2 (hb t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2)
    rw [symNorm, Real.sq_sqrt hbd.1]; linarith [log_one_add_ge_half hbd.1 hle1]
  have hlog_prod : ∑ t ∈ Finset.Icc 1 T, Real.log (1 + symQuadForm (B t)⁻¹ (b t (a t))) =
      Real.log (B (T + 1)).det := by
    rw [← hprod_det T, Real.log_prod]; intro t _
    linarith [(posDef_ge_one_inv_quadForm_le (hB_pd t) (hB_ge t) (b t (a t))).1]
  have htr_le : (B (T + 1)).trace ≤ (d : ℝ) + (T : ℝ) := by
    simp only [B, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Matrix.trace_sum]
    have hsum_le : ∑ τ ∈ Finset.Ico 1 (T + 1),
        (Matrix.vecMulVec (b τ (a τ)) (b τ (a τ))).trace ≤ (T : ℝ) := by
      calc ∑ τ ∈ Finset.Ico 1 (T + 1), (Matrix.vecMulVec (b τ (a τ)) (b τ (a τ))).trace
          = ∑ τ ∈ Finset.Ico 1 (T + 1), dotProduct (b τ (a τ)) (b τ (a τ)) := by
              apply Finset.sum_congr rfl; intro τ _; simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
        _ ≤ ∑ _ ∈ Finset.Ico 1 (T + 1), (1 : ℝ) := Finset.sum_le_sum fun τ hτ => by
              rw [Finset.mem_Ico] at hτ; exact hb τ hτ.1 (by omega)
        _ = (T : ℝ) := by simp [Nat.card_Ico]
    linarith
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hdet_le : (B (T + 1)).det ≤ (1 + (T : ℝ) / (d : ℝ)) ^ d := by
    calc (B (T + 1)).det ≤ ((B (T + 1)).trace / (d : ℝ)) ^ d :=
          posDef_det_le_trace_div_pow hd (hB_pd (T + 1))
      _ ≤ (((d : ℝ) + (T : ℝ)) / (d : ℝ)) ^ d := by
          apply pow_le_pow_left₀ (div_nonneg (hB_pd (T + 1)).trace_pos.le (by positivity))
          exact div_le_div_of_nonneg_right htr_le (by positivity)
      _ = (1 + (T : ℝ) / (d : ℝ)) ^ d := by congr 1; rw [add_div, div_self (by positivity)]
  have hlog_le : Real.log (B (T + 1)).det ≤ (d : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ)) := by
    calc Real.log (B (T + 1)).det
        ≤ Real.log ((1 + (T : ℝ) / (d : ℝ)) ^ d) := Real.log_le_log (hB_pd (T + 1)).det_pos hdet_le
      _ = (d : ℝ) * Real.log (1 + (T : ℝ) / (d : ℝ)) := Real.log_pow _ _
  linarith

private lemma stdGaussVec_eq_withDensity (d : ℕ) :
    stdGaussVec d = (volume : Measure (Fin d → ℝ)).withDensity
      (fun u => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
        Real.exp (-(dotProduct u u) / 2))) := by
  induction d with
  | zero =>
    ext s _
    by_cases h : (0 : Fin 0 → ℝ) ∈ s
    · have hs : s = Set.univ := Set.eq_univ_of_forall fun x => by
        rw [Subsingleton.elim x 0]; exact h
      rw [hs, measure_univ, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      simp [dotProduct, volume_pi, Measure.pi_of_empty]
    · have hs : s = ∅ := Set.eq_empty_of_forall_notMem fun x hx =>
        h (by rw [← Subsingleton.elim x 0]; exact hx)
      rw [hs, measure_empty, measure_empty]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp_g := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => gaussianReal 0 1) 0
    have hmp_v := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hprod_eq : (gaussianReal 0 1).prod (stdGaussVec k) =
        ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))).withDensity
          (fun p => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ (k + 1) *
            Real.exp (-(p.1 ^ 2 + dotProduct p.2 p.2) / 2))) := by
      rw [ih, gaussianReal_of_var_ne_zero 0 one_ne_zero, prod_withDensity
        (measurable_gaussianPDF 0 1) (by fun_prop)]
      congr 1; ext p
      simp only [gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 p.1)]
      congr 1; rw [stdGauss_pdf_eq, pow_succ]
      calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(p.1 ^ 2) / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ ^ k * Real.exp (-(dotProduct p.2 p.2) / 2))
          = ((Real.sqrt (2 * Real.pi))⁻¹ ^ k * (Real.sqrt (2 * Real.pi))⁻¹) *
              (Real.exp (-(p.1 ^ 2) / 2) * Real.exp (-(dotProduct p.2 p.2) / 2)) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ k * (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-(p.1 ^ 2 + dotProduct p.2 p.2) / 2) := by
              rw [← Real.exp_add]; congr 2; simp only [dotProduct, pow_two]; ring
    ext s hs
    have h1 : stdGaussVec (k + 1) s = ((gaussianReal 0 1).prod (stdGaussVec k)) (e.symm ⁻¹' s) := by
      unfold stdGaussVec
      rw [← hmp_g.map_eq, Measure.map_apply e.measurable (e.symm.measurable hs)]
      congr 1; ext x; simp
    rw [h1, hprod_eq, withDensity_apply _ (e.symm.measurable hs), withDensity_apply _ hs]
    have hdens_m : Measurable (fun x : Fin (k + 1) → ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ (k + 1) * Real.exp (-(dotProduct x x) / 2))) := by
      apply ENNReal.measurable_ofReal.comp
      apply measurable_const.mul
      apply Real.continuous_exp.measurable.comp
      have hdot : Measurable (fun x : Fin (k + 1) → ℝ => dotProduct x x) := by
        unfold dotProduct
        exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul (measurable_pi_apply i)
      exact hdot.neg.div_const 2
    have h2 : ∫⁻ x in s, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ (k + 1) *
          Real.exp (-(dotProduct x x) / 2)) ∂(volume : Measure (Fin (k + 1) → ℝ)) =
        ∫⁻ p in e.symm ⁻¹' s, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ (k + 1) *
          Real.exp (-(dotProduct (e.symm p) (e.symm p)) / 2))
          ∂((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))) := by
      have hvol_eq : (volume : Measure (Fin (k + 1) → ℝ)) =
          ((volume : Measure ℝ).prod (volume : Measure (Fin k → ℝ))).map e.symm := hmp_v.symm.map_eq.symm
      rw [hvol_eq, setLIntegral_map hs hdens_m e.symm.measurable]
    rw [h2]; congr 1; ext p; congr 2
    have h0 : e.symm p 0 = p.1 := by simp [e]
    have hsuc : ∀ x : Fin k, e.symm p x.succ = p.2 x := fun x => by simp [e]
    simp only [dotProduct, Fin.sum_univ_succ, h0, hsuc]
    ring

private lemma lintegral_pi_prod_eq_prod_lintegral {d : ℕ}
    (μ : Fin d → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : Fin d → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ v : Fin d → ℝ, (∏ i : Fin d, f i (v i)) ∂(Measure.pi μ) =
    ∏ i : Fin d, ∫⁻ y : ℝ, f i y ∂(μ i) := by
  induction d with
  | zero =>
    simp [Measure.pi_univ]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have hmeas_p : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun i _ =>
          (hf i.succ).comp ((measurable_pi_apply i).comp measurable_snd))
    have hrew : ∀ v : Fin (k + 1) → ℝ, ∏ i : Fin (k + 1), f i (v i) =
        (fun p : ℝ × (Fin k → ℝ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) (e v) := by
      intro v
      have h0 : e v = (v 0, fun i : Fin k => v i.succ) := by
        ext <;> simp [e, Fin.tail]
      simp only [h0, Fin.prod_univ_succ]
    have hprod_m : Measurable (fun x : Fin k → ℝ => ∏ i : Fin k, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    simp_rw [hrew]
    rw [← lintegral_map hmeas_p e.measurable, hmp.map_eq,
      lintegral_prod_mul (hf 0).aemeasurable hprod_m.aemeasurable]
    simp only [Fin.succAbove_zero]
    rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ),
      Fin.prod_univ_succ]

private lemma measurable_finset_sup'_real {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x => s.sup' hs (fun i => f i x)) := by
  revert hs hf
  refine Finset.induction_on s (fun h _ => absurd h Finset.not_nonempty_empty) ?_
  intro a t _ ih hs hft
  by_cases ht : t.Nonempty
  · have heq : (fun x => (insert a t).sup' hs (fun i => f i x)) =
        fun x => max (f a x) (t.sup' ht (fun i => f i x)) := by
      ext x; exact Finset.sup'_insert ht (fun i => f i x)
    rw [heq]
    exact (hft a (Finset.mem_insert_self a t)).max
      (ih ht (fun i hi => hft i (Finset.mem_insert_of_mem hi)))
  · have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    subst hte
    have hsingle : (fun x => (insert a (∅ : Finset ι)).sup' hs (fun i => f i x)) = f a := by
      ext x
      have h1 : (insert a (∅ : Finset ι)).sup' hs (fun i => f i x) =
          ({a} : Finset ι).sup' (Finset.singleton_nonempty a) (fun i => f i x) := rfl
      rw [h1]; exact Finset.sup'_singleton (b := a) (f := fun i => f i x)
    rw [hsingle]
    exact hft a (Finset.mem_insert_self a ∅)

private lemma stdGaussVec_lintegral_quad {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) (ξ : Fin d → ℝ) :
    ∫⁻ u : Fin d → ℝ,
      ENNReal.ofReal (Real.exp (dotProduct u ξ - symQuadForm (M - 1) u / 2))
      ∂(stdGaussVec d) =
    ENNReal.ofReal ((Real.sqrt M.det)⁻¹ * Real.exp (symQuadForm M⁻¹ ξ / 2)) := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hM.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian.eigenvectorUnitary.prop.1
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian.eigenvectorUnitary.prop.2
  have hUdet : |U.det| = 1 := by
    have hsq : U.det ^ 2 = 1 := by
      calc U.det ^ 2 = U.det * U.det := sq _
        _ = Uᵀ.det * U.det := by rw [Matrix.det_transpose]
        _ = (Uᵀ * U).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hUtU, Matrix.det_one]
    nlinarith [abs_nonneg U.det, sq_abs U.det]
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal hM.isHermitian.eigenvalues
  have hspec : M = U * D * Uᵀ := by
    simpa [U, D, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.isHermitian.spectral_theorem
  have hMinv : M⁻¹ = U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
    apply Matrix.inv_eq_right_inv
    calc M * (U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i)⁻¹) * Uᵀ)
        = (U * D * Uᵀ) * (U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i)⁻¹) * Uᵀ) :=
            congr_arg (· * _) hspec
      _ = U * D * (Uᵀ * U) * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i)⁻¹) * Uᵀ := by
            simp only [mul_assoc]
      _ = U * (D * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i)⁻¹)) * Uᵀ := by
            rw [hUtU, mul_one]; simp only [mul_assoc]
      _ = U * 1 * Uᵀ := by
            congr 2; ext i j
            simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
            split_ifs with h <;> simp [h, (hM.eigenvalues_pos _).ne']
      _ = 1 := by rw [mul_one, hUUt]
  have hm1 : Measurable (fun u : Fin d → ℝ =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(dotProduct u u) / 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
      ((show Measurable (fun u : Fin d → ℝ => dotProduct u u) by
          unfold dotProduct
          exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul (measurable_pi_apply i)).neg.div_const 2)))
  have hm2 : Measurable (fun u : Fin d → ℝ =>
      ENNReal.ofReal (Real.exp (dotProduct u ξ - symQuadForm (M - 1) u / 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun i _ =>
          (measurable_pi_apply i).mul measurable_const).sub
        ((Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun i _ =>
          (measurable_pi_apply i).mul
            (Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun j _ =>
              measurable_const.mul (measurable_pi_apply j))).div_const 2)))
  rw [stdGaussVec_eq_withDensity d, lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
  have hsimp_int : (fun u : Fin d → ℝ =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(dotProduct u u) / 2)) *
      ENNReal.ofReal (Real.exp (dotProduct u ξ - symQuadForm (M - 1) u / 2))) =
      fun u : Fin d → ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          Real.exp (dotProduct u ξ - symQuadForm M u / 2)) := by
    ext u; rw [← ENNReal.ofReal_mul (by positivity)]
    apply congr_arg ENNReal.ofReal
    rw [mul_assoc, ← Real.exp_add]
    apply congr_arg ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * ·)
    apply congr_arg Real.exp
    simp only [symQuadForm, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]; ring
  have hsimp_congr : ∫⁻ u : Fin d → ℝ,
      (ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d * Real.exp (-(dotProduct u u) / 2)) *
       ENNReal.ofReal (Real.exp (dotProduct u ξ - symQuadForm (M - 1) u / 2))) ∂volume =
      ∫⁻ u : Fin d → ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          Real.exp (dotProduct u ξ - symQuadForm M u / 2)) ∂volume :=
    lintegral_congr (congr_fun hsimp_int)
  simp only [Pi.mul_apply]
  rw [hsimp_congr]
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' U
  have hmap_vol : (volume : Measure (Fin d → ℝ)).map L = volume := by
    have hdetL : LinearMap.det L = U.det := LinearMap.det_toLin' U
    have hne : LinearMap.det L ≠ 0 := by
      rw [hdetL]; intro h0; rw [h0, abs_zero] at hUdet; norm_num at hUdet
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi hne, hdetL, abs_inv, hUdet]; simp
  have hcov : ∫⁻ u : Fin d → ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          Real.exp (dotProduct u ξ - symQuadForm M u / 2)) ∂volume =
      ∫⁻ v : Fin d → ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          Real.exp (dotProduct (U.mulVec v) ξ - symQuadForm M (U.mulVec v) / 2)) ∂volume := by
    conv_lhs => rw [← hmap_vol]
    have hmeas_q : Measurable (fun u : Fin d → ℝ =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          Real.exp (dotProduct u ξ - symQuadForm M u / 2))) :=
      ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun i _ =>
            (measurable_pi_apply i).mul measurable_const).sub
          ((Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun i _ =>
            (measurable_pi_apply i).mul
              (Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun j _ =>
                measurable_const.mul (measurable_pi_apply j))).div_const 2))))
    exact lintegral_map hmeas_q L.continuous_of_finiteDimensional.measurable
  rw [hcov]
  let w : Fin d → ℝ := Uᵀ.mulVec ξ
  have hrew : (fun v : Fin d → ℝ =>
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
        Real.exp (dotProduct (U.mulVec v) ξ - symQuadForm M (U.mulVec v) / 2))) =
      fun v : Fin d → ℝ => ∏ i : Fin d,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (w i * v i - hM.isHermitian.eigenvalues i * (v i) ^ 2 / 2)) := by
    ext v
    have h1 : dotProduct (U.mulVec v) ξ = dotProduct v w := by
      rw [dotProduct_comm (U.mulVec v) ξ, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        dotProduct_comm]
    have h2 : symQuadForm M (U.mulVec v) = ∑ i : Fin d, hM.isHermitian.eigenvalues i * (v i) ^ 2 := by
      have hmul : Uᵀ * (U * D * Uᵀ) * U = D := by
        calc Uᵀ * (U * D * Uᵀ) * U = (Uᵀ * U) * D * (Uᵀ * U) := by simp only [mul_assoc]
          _ = D := by rw [hUtU, one_mul, mul_one]
      calc symQuadForm M (U.mulVec v)
          = dotProduct (U.mulVec v) ((U * D * Uᵀ).mulVec (U.mulVec v)) := by rw [symQuadForm, hspec]
        _ = dotProduct v (Uᵀ.mulVec ((U * D * Uᵀ).mulVec (U.mulVec v))) := by
              rw [dotProduct_comm (U.mulVec v), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
                dotProduct_comm]
        _ = dotProduct v ((Uᵀ * (U * D * Uᵀ) * U).mulVec v) := by
              simp only [Matrix.mulVec_mulVec, mul_assoc]
        _ = dotProduct v (D.mulVec v) := by rw [hmul]
        _ = ∑ i : Fin d, hM.isHermitian.eigenvalues i * (v i) ^ 2 := by
              simp [D, dotProduct, Matrix.mulVec_diagonal, pow_two]; congr 1; ext i; ring
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2; rw [h1, h2]
    simp only [dotProduct, Finset.sum_sub_distrib, Finset.sum_div]
    simp_rw [mul_comm (v _) (w _)]
  rw [hrew]
  have hpi_prod : ∫⁻ v : Fin d → ℝ,
        ∏ i : Fin d, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (w i * v i - hM.isHermitian.eigenvalues i * (v i) ^ 2 / 2))
        ∂(volume : Measure (Fin d → ℝ)) =
      ∏ i : Fin d, ∫⁻ y : ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (w i * y - hM.isHermitian.eigenvalues i * y ^ 2 / 2)) ∂volume := by
    change ∫⁻ v : Fin d → ℝ, _ ∂(Measure.pi fun _ : Fin d => (volume : Measure ℝ)) = _
    exact lintegral_pi_prod_eq_prod_lintegral (fun _ : Fin d => (volume : Measure ℝ))
      (fun i y => ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (w i * y - hM.isHermitian.eigenvalues i * y ^ 2 / 2)))
      (fun i => ENNReal.measurable_ofReal.comp (measurable_const.mul
        (Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_id).sub
            ((measurable_const.mul (measurable_id.pow_const 2)).div_const 2)))))
  rw [hpi_prod]
  have h1d : ∀ i : Fin d,
      ∫⁻ y : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (w i * y - hM.isHermitian.eigenvalues i * y ^ 2 / 2)) ∂volume =
      ENNReal.ofReal ((Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ *
        Real.exp ((w i) ^ 2 / (2 * hM.isHermitian.eigenvalues i))) := by
    intro i; set lam := hM.isHermitian.eigenvalues i
    have hlam : 0 < lam := hM.eigenvalues_pos i
    have hrew1 : (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (w i * y - lam * y ^ 2 / 2)) =
        fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((w i) ^ 2 / (2 * lam)) *
          Real.exp (-(lam / 2) * (y - w i / lam) ^ 2) := by
      ext y; rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp [hlam.ne']; ring
    have hint1 : Integrable (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.exp (w i * y - lam * y ^ 2 / 2)) volume := by
      rw [hrew1]
      exact ((integrable_exp_neg_mul_sq (by positivity : 0 < lam / 2)).comp_sub_right
        (w i / lam)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint1 (Filter.Eventually.of_forall fun _ => by positivity)]
    congr 1
    rw [hrew1, integral_const_mul, integral_sub_right_eq_self
      (fun y => Real.exp (-(lam / 2) * y ^ 2)) (w i / lam), integral_gaussian (lam / 2),
      show Real.pi / (lam / 2) = (2 * Real.pi) / lam by field_simp,
      Real.sqrt_div (by positivity)]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr hlam).ne']
  have hnn_1d : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      0 ≤ (Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ *
        Real.exp ((w i) ^ 2 / (2 * hM.isHermitian.eigenvalues i)) :=
    fun i _ => mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  simp_rw [h1d]
  rw [← ENNReal.ofReal_prod_of_nonneg hnn_1d, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 1
  have hdet_eq : ∏ i : Fin d, (Real.sqrt (hM.isHermitian.eigenvalues i))⁻¹ = (Real.sqrt M.det)⁻¹ := by
    rw [Finset.prod_inv_distrib, ← Real.sqrt_prod _ (fun i _ => (hM.eigenvalues_pos i).le)]
    congr 2; exact hM.isHermitian.det_eq_prod_eigenvalues.symm
  have hquad_eq : ∑ i : Fin d, (w i) ^ 2 / (2 * hM.isHermitian.eigenvalues i) =
      symQuadForm M⁻¹ ξ / 2 := by
    have : symQuadForm M⁻¹ ξ = ∑ i : Fin d, (w i) ^ 2 / hM.isHermitian.eigenvalues i := by
      rw [symQuadForm, hMinv, show ((U * Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i)⁻¹)) * Uᵀ).mulVec ξ =
          U.mulVec ((Matrix.diagonal fun i => (hM.isHermitian.eigenvalues i)⁻¹).mulVec (Uᵀ.mulVec ξ)) by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]]
      calc dotProduct ξ (U.mulVec ((Matrix.diagonal fun i => (hM.isHermitian.eigenvalues i)⁻¹).mulVec (Uᵀ.mulVec ξ)))
          = dotProduct w ((Matrix.diagonal fun i => (hM.isHermitian.eigenvalues i)⁻¹).mulVec w) := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = ∑ i : Fin d, (w i) ^ 2 / hM.isHermitian.eigenvalues i := by
              simp only [dotProduct, Matrix.mulVec_diagonal, pow_two, div_eq_mul_inv]
              apply Finset.sum_congr rfl; intro i _; ring
    rw [this, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hdet_eq, hquad_eq]

private lemma condSubGaussian_rand_lam {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (mBox : {m' : MeasurableSpace Ω // m' ≤ mΩ})
    {η lam : Ω → ℝ} {R : ℝ} (hη_meas : Measurable η) (hη : condSubGaussian P mBox.1 η R)
    (hlam : Measurable[mBox.1] lam) {B : Set Ω} (hB : MeasurableSet[mBox.1] B) :
    ∫⁻ ω in B, ENNReal.ofReal (Real.exp (lam ω * η ω - (lam ω) ^ 2 * R ^ 2 / 2)) ∂P ≤ P B := by
  haveI : SigmaFinite (P.trim mBox.2) := (isFiniteMeasure_trim mBox.2).toSigmaFinite
  let A : ℕ → ℤ → Set Ω := fun n k =>
    B ∩ {ω | (k : ℝ) / (2 : ℝ) ^ n ≤ lam ω ∧ lam ω < ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n}
  have hA_meas : ∀ n k, MeasurableSet[mBox.1] (A n k) := fun n k =>
    hB.inter ((measurableSet_le measurable_const hlam).inter (measurableSet_lt hlam measurable_const))
  have hA_disj : ∀ n, Pairwise (fun k1 k2 : ℤ => Disjoint (A n k1) (A n k2)) := by
    intro n k1 k2 hne; rw [Set.disjoint_left]; intro ω h1 h2
    have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h1' : k1 < k2 + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp (lt_of_le_of_lt h1.2.1 h2.2.2)
    have h2' : k2 < k1 + 1 := by exact_mod_cast (div_lt_div_iff_of_pos_right hpow).mp (lt_of_le_of_lt h2.2.1 h1.2.2)
    omega
  have hA_union : ∀ n, (⋃ k : ℤ, A n k) = B := by
    intro n; ext ω; simp only [Set.mem_iUnion, A, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, hωB, _⟩; exact hωB
    · intro hωB
      refine ⟨⌊lam ω * (2 : ℝ) ^ n⌋, hωB, ?_, ?_⟩
      · rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
      · rw [lt_div_iff₀ (by positivity)]; push_cast; exact Int.lt_floor_add_one _
  let err : ℕ → ℝ → ℝ := fun n x => (2 * |x| / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ (2 * n)) * R ^ 2 / 2
  let fn : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (Real.exp (lam ω * η ω - (lam ω) ^ 2 * R ^ 2 / 2 - err n (lam ω)))
  have hfn_meas : ∀ n, Measurable (fn n) := fun n => by
    have hlm : Measurable lam := hlam.mono mBox.2 le_rfl; unfold fn err; fun_prop
  have hconst_step : ∀ (S : Set Ω), MeasurableSet[mBox.1] S → ∀ (c : ℝ) (g : Ω → ℝ),
      StronglyMeasurable[mBox.1] g → (∀ ω ∈ S, 0 ≤ g ω ∧ g ω ≤ 1) →
      ∫⁻ ω in S, ENNReal.ofReal (g ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2)) ∂P ≤
      ∫⁻ ω in S, ENNReal.ofReal (g ω) ∂P := by
    intro S hS c g hg hg_bd
    have hi : Integrable (fun ω => Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2)) P :=
      ((hη.2.2 c).1.const_mul (Real.exp (-(c ^ 2 * R ^ 2 / 2)))).congr
        (Filter.Eventually.of_forall fun ω => by dsimp only; rw [← Real.exp_add]; congr 1; ring)
    have hgi : Integrable (fun ω => g ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2)) (P.restrict S) := by
      refine hi.integrableOn.mono' ((hg.mono mBox.2).mul ((by fun_prop : Measurable fun ω => Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2)).stronglyMeasurable)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (mBox.2 S hS)] with ω hω
      have hbd := hg_bd ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hbd.1, abs_of_pos (Real.exp_pos _)]
      nlinarith [Real.exp_pos (c * η ω - c ^ 2 * R ^ 2 / 2)]
    let gS : Ω → ℝ := S.indicator g
    have hgS_meas : StronglyMeasurable[mBox.1] gS := hg.indicator hS
    have hgS_int : Integrable (fun ω => gS ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2)) P := by
      rw [show Integrable (fun ω => g ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2)) (P.restrict S) = IntegrableOn (fun ω => g ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2)) S P from rfl, ← integrable_indicator_iff (mBox.2 S hS)] at hgi
      exact hgi.congr (Filter.Eventually.of_forall fun ω => by by_cases hω : ω ∈ S <;> simp [gS, hω])
    have hgS_le1 : Integrable gS P := by
      refine (integrable_const (1 : ℝ)).mono' (hgS_meas.mono mBox.2).aestronglyMeasurable ?_
      filter_upwards with ω
      by_cases hω : ω ∈ S
      · simp [gS, hω, abs_of_nonneg (hg_bd ω hω).1, (hg_bd ω hω).2]
      · simp [gS, hω]
    have hpull := condExp_mul_of_stronglyMeasurable_left hgS_meas hgS_int hi
    have hcond_c : P[fun ω => Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2) | mBox.1] ≤ᵐ[P] 1 := by
      have hrew : (fun ω => Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2)) =
          Real.exp (-(c ^ 2 * R ^ 2 / 2)) • (fun ω => Real.exp (c * η ω)) := by
        ext ω; simp only [Pi.smul_apply, smul_eq_mul]; rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      have hsm : P[Real.exp (-(c ^ 2 * R ^ 2 / 2)) • (fun ω => Real.exp (c * η ω)) | mBox.1] =ᵐ[P]
          fun ω => Real.exp (-(c ^ 2 * R ^ 2 / 2)) * P[fun ω' => Real.exp (c * η ω') | mBox.1] ω := by
        filter_upwards [condExp_smul (Real.exp (-(c ^ 2 * R ^ 2 / 2)))
          (fun ω => Real.exp (c * η ω)) mBox.1 (μ := P)] with ω hω
        simpa only [Pi.smul_apply, smul_eq_mul] using hω
      filter_upwards [hsm, (hη.2.2 c).2] with ω h1 h2
      rw [h1]
      have h2' : P[fun ω' => Real.exp (c * η ω') | mBox.1] ω ≤ Real.exp (c ^ 2 * R ^ 2 / 2) := h2
      calc Real.exp (-(c ^ 2 * R ^ 2 / 2)) * P[fun ω' => Real.exp (c * η ω') | mBox.1] ω
          ≤ Real.exp (-(c ^ 2 * R ^ 2 / 2)) * Real.exp (c ^ 2 * R ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hle_int : ∫ ω in S, g ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2) ∂P ≤
        ∫ ω in S, g ω ∂P := by
      have hl : ∫ ω in S, g ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2) ∂P =
          ∫ ω, gS ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2) ∂P := by
        rw [← integral_indicator (mBox.2 S hS)]; congr 1; ext ω
        by_cases hω : ω ∈ S <;> simp [gS, hω]
      have hr : ∫ ω in S, g ω ∂P = ∫ ω, gS ω ∂P := by rw [← integral_indicator (mBox.2 S hS)]
      rw [hl, hr, ← integral_condExp (μ := P) mBox.2,
        integral_congr_ae (show P[fun ω => gS ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2) | mBox.1] =ᵐ[P] _ from hpull)]
      apply integral_mono_ae (integrable_condExp.congr hpull) hgS_le1
      filter_upwards [hcond_c] with ω hω
      by_cases hωS : ω ∈ S
      · simp only [Pi.mul_apply, gS, Set.indicator_of_mem hωS]
        exact mul_le_of_le_one_right (hg_bd ω hωS).1 hω
      · simp [gS, hωS]
    have hg_nn : 0 ≤ᵐ[P.restrict S] g := by
      filter_upwards [ae_restrict_mem (mBox.2 S hS)] with ω hω; exact (hg_bd ω hω).1
    have hgf_nn : 0 ≤ᵐ[P.restrict S] fun ω => g ω * Real.exp (c * η ω - c ^ 2 * R ^ 2 / 2) := by
      filter_upwards [ae_restrict_mem (mBox.2 S hS)] with ω hω
      exact mul_nonneg (hg_bd ω hω).1 (Real.exp_pos _).le
    rw [← ofReal_integral_eq_lintegral_ofReal hgi hgf_nn,
      ← ofReal_integral_eq_lintegral_ofReal
        (hgS_le1.integrableOn.congr_fun (fun ω hω => by simp [gS, hω]) (mBox.2 S hS)) hg_nn]
    exact ENNReal.ofReal_le_ofReal hle_int
  have hpiece : ∀ n k, ∫⁻ ω in A n k, fn n ω ∂P ≤ P (A n k) := by
    intro n k
    set a : ℝ := (k : ℝ) / (2 : ℝ) ^ n
    set b : ℝ := ((k + 1 : ℤ) : ℝ) / (2 : ℝ) ^ n
    have hba : b - a = 1 / (2 : ℝ) ^ n := by simp [a, b]; push_cast; ring
    have hba_pos : 0 < b - a := by rw [hba]; positivity
    let θ : Ω → ℝ := fun ω => (lam ω - a) / (b - a)
    have hθ_meas : StronglyMeasurable[mBox.1] θ :=
      ((hlam.sub measurable_const).div_const _).stronglyMeasurable
    have hθ_bd : ∀ ω ∈ A n k, 0 ≤ θ ω ∧ θ ω ≤ 1 := fun ω hω =>
      ⟨div_nonneg (by linarith [hω.2.1]) hba_pos.le, (div_le_one hba_pos).mpr (by linarith [hω.2.2])⟩
    have h1θ_bd : ∀ ω ∈ A n k, 0 ≤ 1 - θ ω ∧ 1 - θ ω ≤ 1 := fun ω hω =>
      ⟨by linarith [(hθ_bd ω hω).2], by linarith [(hθ_bd ω hω).1]⟩
    have hpw : ∀ ω ∈ A n k, fn n ω ≤
        ENNReal.ofReal (θ ω * Real.exp (b * η ω - b ^ 2 * R ^ 2 / 2)) +
        ENNReal.ofReal ((1 - θ ω) * Real.exp (a * η ω - a ^ 2 * R ^ 2 / 2)) := by
      intro ω hω; have hb' := hθ_bd ω hω
      rw [← ENNReal.ofReal_add (mul_nonneg hb'.1 (Real.exp_pos _).le)
        (mul_nonneg (by linarith [hb'.2]) (Real.exp_pos _).le)]
      apply ENNReal.ofReal_le_ofReal
      have harg : lam ω * η ω = θ ω * (b * η ω) + (1 - θ ω) * (a * η ω) := by
        simp only [θ]; field_simp [hba_pos.ne']; ring
      have hsq_bd : ∀ c : ℝ, |c - lam ω| ≤ 1 / (2 : ℝ) ^ n →
          c ^ 2 ≤ (lam ω) ^ 2 + 2 * |lam ω| / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ (2 * n) := by
        intro c hdiff
        have h1 : c ^ 2 - (lam ω) ^ 2 = (c - lam ω) * (2 * lam ω + (c - lam ω)) := by ring
        have h2 : |c - lam ω| * |2 * lam ω + (c - lam ω)| ≤
            (1 / (2 : ℝ) ^ n) * (2 * |lam ω| + 1 / (2 : ℝ) ^ n) := by
          apply mul_le_mul hdiff _ (abs_nonneg _) (by positivity)
          calc |2 * lam ω + (c - lam ω)| ≤ |2 * lam ω| + |c - lam ω| := abs_add_le _ _
            _ = 2 * |lam ω| + |c - lam ω| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |lam ω| + 1 / (2 : ℝ) ^ n := by linarith
        have h3 : (1 / (2 : ℝ) ^ n) * (2 * |lam ω| + 1 / (2 : ℝ) ^ n) =
            2 * |lam ω| / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ (2 * n) := by
          rw [mul_add, one_div_mul_eq_div, div_mul_div_comm, one_mul, ← pow_add, show n + n = 2 * n by omega]
        have h4 : |c ^ 2 - (lam ω) ^ 2| = |c - lam ω| * |2 * lam ω + (c - lam ω)| := by
          rw [h1, abs_mul]
        linarith [le_abs_self (c ^ 2 - (lam ω) ^ 2)]
      have ha_sq := hsq_bd a (by rw [abs_le]; constructor <;> linarith [hω.2.1, hω.2.2, hba])
      have hb_sq := hsq_bd b (by rw [abs_le]; constructor <;> linarith [hω.2.1, hω.2.2, hba])
      have hcv := convexOn_exp.2 (Set.mem_univ (b * η ω)) (Set.mem_univ (a * η ω))
        hb'.1 (by linarith [hb'.2] : 0 ≤ 1 - θ ω) (by ring : θ ω + (1 - θ ω) = 1)
      simp only [smul_eq_mul] at hcv
      rw [← harg] at hcv
      set D := (lam ω) ^ 2 * R ^ 2 / 2 + err n (lam ω)
      have hDa : a ^ 2 * R ^ 2 / 2 ≤ D := by simp only [D, err]; nlinarith [sq_nonneg R]
      have hDb : b ^ 2 * R ^ 2 / 2 ≤ D := by simp only [D, err]; nlinarith [sq_nonneg R]
      calc Real.exp (lam ω * η ω - (lam ω) ^ 2 * R ^ 2 / 2 - err n (lam ω))
          = Real.exp (-D) * Real.exp (lam ω * η ω) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-D) * (θ ω * Real.exp (b * η ω) + (1 - θ ω) * Real.exp (a * η ω)) :=
            mul_le_mul_of_nonneg_left hcv (Real.exp_pos _).le
        _ = θ ω * Real.exp (b * η ω - D) + (1 - θ ω) * Real.exp (a * η ω - D) := by
            rw [mul_add]; congr 1 <;>
              (rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring)
        _ ≤ θ ω * Real.exp (b * η ω - b ^ 2 * R ^ 2 / 2) +
            (1 - θ ω) * Real.exp (a * η ω - a ^ 2 * R ^ 2 / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hb'.1)
              (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by linarith [hb'.2]))
    have hsum_eq : ∫⁻ ω in A n k, ENNReal.ofReal (θ ω) ∂P +
        ∫⁻ ω in A n k, ENNReal.ofReal (1 - θ ω) ∂P = P (A n k) := by
      rw [← lintegral_add_left (f := fun ω => ENNReal.ofReal (θ ω))
        (ENNReal.measurable_ofReal.comp (hθ_meas.measurable.mono mBox.2 le_rfl))]
      have heq1 : ∫⁻ ω in A n k, (ENNReal.ofReal (θ ω) + ENNReal.ofReal (1 - θ ω)) ∂P =
          ∫⁻ _ in A n k, (1 : ℝ≥0∞) ∂P := by
        apply setLIntegral_congr_fun (mBox.2 _ (hA_meas n k))
        intro ω hω
        have hb' := hθ_bd ω hω
        dsimp only
        rw [← ENNReal.ofReal_add hb'.1 (by linarith [hb'.2])]; simp
      rw [heq1, setLIntegral_one]
    calc ∫⁻ ω in A n k, fn n ω ∂P
        ≤ ∫⁻ ω in A n k, (ENNReal.ofReal (θ ω * Real.exp (b * η ω - b ^ 2 * R ^ 2 / 2)) +
            ENNReal.ofReal ((1 - θ ω) * Real.exp (a * η ω - a ^ 2 * R ^ 2 / 2))) ∂P :=
            setLIntegral_mono_ae' (mBox.2 _ (hA_meas n k)) (Filter.Eventually.of_forall hpw)
      _ = ∫⁻ ω in A n k, ENNReal.ofReal (θ ω * Real.exp (b * η ω - b ^ 2 * R ^ 2 / 2)) ∂P +
          ∫⁻ ω in A n k, ENNReal.ofReal ((1 - θ ω) * Real.exp (a * η ω - a ^ 2 * R ^ 2 / 2)) ∂P :=
            lintegral_add_left (ENNReal.measurable_ofReal.comp
              ((hθ_meas.measurable.mono mBox.2 le_rfl).mul (by fun_prop))) _
      _ ≤ ∫⁻ ω in A n k, ENNReal.ofReal (θ ω) ∂P +
          ∫⁻ ω in A n k, ENNReal.ofReal (1 - θ ω) ∂P :=
            add_le_add (hconst_step (A n k) (hA_meas n k) b θ hθ_meas hθ_bd)
              (hconst_step (A n k) (hA_meas n k) a (fun ω => 1 - θ ω)
                (stronglyMeasurable_const.sub hθ_meas) h1θ_bd)
      _ = P (A n k) := hsum_eq
  have hbound_n : ∀ n, ∫⁻ ω in B, fn n ω ∂P ≤ P B := by
    intro n
    rw [← hA_union n, lintegral_iUnion (fun k => mBox.2 _ (hA_meas n k)) (hA_disj n),
      measure_iUnion (hA_disj n) (fun k => mBox.2 _ (hA_meas n k))]
    exact ENNReal.tsum_le_tsum (hpiece n)
  have hmono : ∀ ω, Monotone (fun n => fn n ω) := by
    intro ω n1 n2 hn; apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
    have herr_anti : err n2 (lam ω) ≤ err n1 (lam ω) := by
      simp only [err]
      have ha : 2 * |lam ω| / (2 : ℝ) ^ n2 ≤ 2 * |lam ω| / (2 : ℝ) ^ n1 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      have hb : 1 / (2 : ℝ) ^ (2 * n2) ≤ 1 / (2 : ℝ) ^ (2 * n1) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      nlinarith [sq_nonneg R]
    linarith
  have hsup : ∀ ω, (⨆ n, fn n ω) =
      ENNReal.ofReal (Real.exp (lam ω * η ω - (lam ω) ^ 2 * R ^ 2 / 2)) := by
    intro ω
    have hlim_err : Filter.Tendsto (fun n => err n (lam ω)) Filter.atTop (nhds 0) := by
      simp only [err]
      have h1 : Filter.Tendsto (fun n : ℕ => 2 * |lam ω| / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
      have h2 : Filter.Tendsto (fun n : ℕ => 1 / (2 : ℝ) ^ (2 * n)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
          (Filter.tendsto_atTop_mono (fun n : ℕ => show n ≤ 2 * n by omega) Filter.tendsto_id))
      simpa using ((h1.add h2).mul_const (R ^ 2)).div_const 2
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hmono ω))
      ((ENNReal.continuous_ofReal.comp Real.continuous_exp).continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub hlim_err))
  calc ∫⁻ ω in B, ENNReal.ofReal (Real.exp (lam ω * η ω - (lam ω) ^ 2 * R ^ 2 / 2)) ∂P
      = ∫⁻ ω in B, (⨆ n, fn n ω) ∂P := by simp_rw [← hsup]
    _ = ⨆ n, ∫⁻ ω in B, fn n ω ∂P := lintegral_iSup hfn_meas (fun i j hij ω => hmono ω hij)
    _ ≤ P B := iSup_le hbound_n

private lemma lintegral_mul_subGaussian {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (mBox : {m' : MeasurableSpace Ω // m' ≤ mΩ})
    {η lam : Ω → ℝ} {R : ℝ} (hη_meas : Measurable η) (hη : condSubGaussian P mBox.1 η R)
    (hlam : Measurable[mBox.1] lam) {w : Ω → ℝ≥0∞} (hw : Measurable[mBox.1] w)
    {B : Set Ω} (hB : MeasurableSet[mBox.1] B) :
    ∫⁻ ω in B, w ω * ENNReal.ofReal (Real.exp (lam ω * η ω - (lam ω) ^ 2 * R ^ 2 / 2)) ∂P ≤
      ∫⁻ ω in B, w ω ∂P := by
  let g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (lam ω * η ω - (lam ω) ^ 2 * R ^ 2 / 2))
  have hg_meas : Measurable g := by
    have hlm : Measurable lam := hlam.mono mBox.2 le_rfl; unfold g; fun_prop
  let ea : ℕ → @SimpleFunc Ω mBox.1 ℝ≥0∞ := fun n => @SimpleFunc.eapprox Ω mBox.1 w n
  have hsimple : ∀ (φ : @SimpleFunc Ω mBox.1 ℝ≥0∞),
      ∫⁻ ω in B, φ ω * g ω ∂P ≤ ∫⁻ ω in B, φ ω ∂P := by
    intro φ
    refine @SimpleFunc.induction Ω ℝ≥0∞ mBox.1 _
      (fun ψ => ∫⁻ ω in B, ψ ω * g ω ∂P ≤ ∫⁻ ω in B, ψ ω ∂P) ?_ ?_ φ
    · intro c s hs
      have h1 : ∫⁻ ω in B, (@SimpleFunc.piecewise Ω ℝ≥0∞ mBox.1 s hs (@SimpleFunc.const Ω ℝ≥0∞ mBox.1 c) (@SimpleFunc.const Ω ℝ≥0∞ mBox.1 0)) ω * g ω ∂P =
          c * ∫⁻ ω in B ∩ s, g ω ∂P := by
        rw [← lintegral_indicator (mBox.2 _ (hB.inter hs)), ← lintegral_const_mul c
          (hg_meas.indicator (mBox.2 _ (hB.inter hs))), ← lintegral_indicator (mBox.2 B hB)]
        congr 1; ext ω; by_cases h1' : ω ∈ B <;> by_cases h2' : ω ∈ s <;> simp [h1', h2']
      have h2 : ∫⁻ ω in B, (@SimpleFunc.piecewise Ω ℝ≥0∞ mBox.1 s hs (@SimpleFunc.const Ω ℝ≥0∞ mBox.1 c) (@SimpleFunc.const Ω ℝ≥0∞ mBox.1 0)) ω ∂P =
          c * P (B ∩ s) := by
        rw [← lintegral_indicator (mBox.2 B hB)]
        have : Set.indicator B (fun ω => (@SimpleFunc.piecewise Ω ℝ≥0∞ mBox.1 s hs (@SimpleFunc.const Ω ℝ≥0∞ mBox.1 c) (@SimpleFunc.const Ω ℝ≥0∞ mBox.1 0)) ω) =
            Set.indicator (B ∩ s) (fun _ => c) := by
          ext ω; by_cases h1' : ω ∈ B <;> by_cases h2' : ω ∈ s <;> simp [h1', h2']
        rw [this, lintegral_indicator (mBox.2 _ (hB.inter hs)), setLIntegral_const]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (condSubGaussian_rand_lam P mBox hη_meas hη hlam (hB.inter hs)) bot_le
    · intro φ1 φ2 _ h1 h2
      have hφ1_m : Measurable (fun ω => φ1 ω) := (@SimpleFunc.measurable Ω ℝ≥0∞ mBox.1 _ φ1).mono mBox.2 le_rfl
      calc ∫⁻ ω in B, (φ1 + φ2) ω * g ω ∂P
          = ∫⁻ ω in B, (φ1 ω * g ω + φ2 ω * g ω) ∂P := lintegral_congr fun ω => by simp [add_mul]
        _ = ∫⁻ ω in B, φ1 ω * g ω ∂P + ∫⁻ ω in B, φ2 ω * g ω ∂P :=
            lintegral_add_left (hφ1_m.mul hg_meas) (fun ω => φ2 ω * g ω)
        _ ≤ ∫⁻ ω in B, φ1 ω ∂P + ∫⁻ ω in B, φ2 ω ∂P := add_le_add h1 h2
        _ = ∫⁻ ω in B, (φ1 ω + φ2 ω) ∂P := (lintegral_add_left hφ1_m (fun ω => φ2 ω)).symm
        _ = ∫⁻ ω in B, (φ1 + φ2) ω ∂P := rfl
  have hsup_w : ∀ ω, (⨆ n, ea n ω) = w ω := fun ω => @SimpleFunc.iSup_eapprox_apply Ω mBox.1 w hw ω
  have hsup_wg : ∀ ω, w ω * g ω = ⨆ n, ea n ω * g ω := fun ω => by
    rw [← hsup_w ω, ENNReal.iSup_mul]
  calc ∫⁻ ω in B, w ω * g ω ∂P
      = ∫⁻ ω in B, (⨆ n, ea n ω * g ω) ∂P := by simp_rw [← hsup_wg]
    _ = ⨆ n, ∫⁻ ω in B, ea n ω * g ω ∂P :=
        lintegral_iSup (fun n => ((@SimpleFunc.measurable Ω ℝ≥0∞ mBox.1 _ (ea n)).mono mBox.2 le_rfl).mul hg_meas)
          (fun i j hij ω => mul_le_mul_of_nonneg_right (@SimpleFunc.monotone_eapprox Ω mBox.1 w i j hij ω) bot_le)
    _ ≤ ⨆ n, ∫⁻ ω in B, ea n ω ∂P := iSup_mono (fun n => hsimple (ea n))
    _ ≤ ∫⁻ ω in B, w ω ∂P := iSup_le (fun n => setLIntegral_mono_ae' (mBox.2 B hB)
          (Filter.Eventually.of_forall fun ω _ => by
            rw [← hsup_w ω]; exact le_iSup (fun k => ea k ω) n))

private lemma measurable_matrix_inv {d : ℕ} :
    Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) := by
  have hA : (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) = fun A => (A.det)⁻¹ • A.adjugate := by
    ext A; simp [Matrix.inv_def]
  rw [hA]
  refine (continuous_id.matrix_det.measurable.inv).smul ?_
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have hupd : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ =>
      Aᵀ.updateCol j (Pi.single i 1)) :=
    Measurable.of_eval fun r => Measurable.of_eval fun c => by
      by_cases hc : c = j
      · simp [Matrix.updateCol_apply, hc]
      · simp [Matrix.updateCol_apply, hc]
        exact (measurable_pi_apply r).comp (measurable_pi_apply c)
  have hm : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => (Aᵀ.updateCol j (Pi.single i 1)).det) :=
    continuous_id.matrix_det.measurable.comp hupd
  convert hm using 1
  ext A; simp [Matrix.adjugate_apply, Matrix.cramer_apply]

private lemma ayps_anytime_bound {d N T : ℕ} {R δ δ' : ℝ}
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (hR : 0 < R) (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) :
    P.real {ω | ∃ t, 1 ≤ t ∧ t ≤ T ∧ ∃ i : Fin N,
      |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| >
        (R * Real.sqrt ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (1 / δ')) + 1) *
          tsS M t i ω} ≤ δ' := by
  let ξ : ℕ → Ω → Fin d → ℝ := fun k ω =>
    ∑ τ ∈ Finset.Icc 1 k,
      (M.r τ (M.a τ ω) ω - dotProduct (M.b τ (M.a τ ω) ω) M.μ) • M.b τ (M.a τ ω) ω
  let Mmat : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun k ω => tsDesignMat M.b M.a (k + 1) ω
  let W : (Fin d → ℝ) → ℕ → Ω → ℝ≥0∞ := fun u k ω =>
    ENNReal.ofReal (Real.exp (dotProduct u (ξ k ω) / R - symQuadForm (Mmat k ω - 1) u / 2))
  let Z : ℕ → Ω → ℝ≥0∞ := fun k ω =>
    ENNReal.ofReal ((Real.sqrt (Mmat k ω).det)⁻¹ * Real.exp (symQuadForm (Mmat k ω)⁻¹ (ξ k ω) / (2 * R ^ 2)))
  have hM_pd : ∀ k ω, (Mmat k ω).PosDef := fun k ω => designMat_posDef M.b M.a (k + 1) ω
  have hZ_eq : ∀ k ω, ∫⁻ u : Fin d → ℝ, W u k ω ∂(stdGaussVec d) = Z k ω := by
    intro k ω
    have := stdGaussVec_lintegral_quad (hM_pd k ω) (fun i => ξ k ω i / R)
    have hrew1 : (fun u : Fin d → ℝ => W u k ω) = fun u =>
        ENNReal.ofReal (Real.exp (dotProduct u (fun i => ξ k ω i / R) - symQuadForm (Mmat k ω - 1) u / 2)) := by
      ext u; unfold W; congr 2
      have : dotProduct u (fun i => ξ k ω i / R) = dotProduct u (ξ k ω) / R := by
        simp [dotProduct, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
      rw [this]
    rw [hrew1, this]; unfold Z; congr 3
    have : symQuadForm (Mmat k ω)⁻¹ (fun i => ξ k ω i / R) =
        symQuadForm (Mmat k ω)⁻¹ (ξ k ω) / R ^ 2 := by
      have hsc : (fun i => ξ k ω i / R) = R⁻¹ • ξ k ω := by ext i; simp [div_eq_inv_mul]
      rw [hsc, symQuadForm, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      simp only [symQuadForm]; field_simp [hR.ne']
    rw [this]; ring
  have hbm_next : ∀ m, m + 1 ≤ T → Measurable[M.F' m] (fun ω => M.b (m + 1) (M.a (m + 1) ω) ω) := by
    intro m hm
    have hsum : (fun ω => M.b (m + 1) (M.a (m + 1) ω) ω) =
        fun ω => ∑ i : Fin N, if M.a (m + 1) ω = i then M.b (m + 1) i ω else 0 := by
          ext ω j
          simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single (M.a (m + 1) ω)]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro h; exact absurd (Finset.mem_univ _) h
    have ha_m : Measurable[M.F' m] (M.a (m + 1)) := by
      simpa using M.ha_meas' (m + 1) (by omega) hm
    rw [hsum]; refine Finset.measurable_sum _ fun i _ =>
      Measurable.ite (ha_m (measurableSet_singleton i))
        ((M.hb_meas (m + 1) (by omega) hm i).mono (M.hFF' (m + 1) (by omega) hm).1 le_rfl) measurable_const
  have hξ_meas : ∀ k, k ≤ T → Measurable[M.F' k] (ξ k) := by
    intro k hk; induction k with
    | zero => simp [ξ]
    | succ m ih =>
      have hrew : ξ (m + 1) = fun ω => ξ m ω +
          (M.r (m + 1) (M.a (m + 1) ω) ω - dotProduct (M.b (m + 1) (M.a (m + 1) ω) ω) M.μ) •
            M.b (m + 1) (M.a (m + 1) ω) ω := by
        ext ω i; simp only [ξ, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), Finset.sum_apply, Pi.add_apply]
      rw [hrew]
      have hbm' := (hbm_next m hk).mono (M.F'.mono (Nat.le_succ m)) le_rfl
      have hηm : Measurable[M.F' (m + 1)] (fun ω =>
          M.r (m + 1) (M.a (m + 1) ω) ω - dotProduct (M.b (m + 1) (M.a (m + 1) ω) ω) M.μ) :=
        (M.hr_obs_meas' (m + 1) (by omega) hk).sub
          (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hbm').mul measurable_const)
      exact ((ih (by omega)).mono (M.F'.mono (Nat.le_succ m)) le_rfl).add (hηm.smul hbm')
  have hM_meas : ∀ k, k ≤ T → Measurable[M.F' k] (Mmat k) := by
    intro k hk; induction k with
    | zero => simp [Mmat, tsDesignMat]
    | succ m ih =>
      have hrew : Mmat (m + 1) = fun ω => Mmat m ω +
          Matrix.vecMulVec (M.b (m + 1) (M.a (m + 1) ω) ω) (M.b (m + 1) (M.a (m + 1) ω) ω) := by
        ext ω i j
        simp only [Mmat, tsDesignMat]
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1)]
        simp only [Matrix.add_apply, Matrix.sum_apply, add_assoc]
      rw [hrew]
      have hmat_add : Measurable[M.F' m] (fun ω =>
          Matrix.vecMulVec (M.b (m + 1) (M.a (m + 1) ω) ω) (M.b (m + 1) (M.a (m + 1) ω) ω)) :=
        @measurable_pi_lambda Ω (Fin d) (fun _ => Fin d → ℝ) (M.F' m) _ _ fun i =>
          @measurable_pi_lambda Ω (Fin d) (fun _ => ℝ) (M.F' m) _ _ fun j =>
            ((measurable_pi_apply i).comp (hbm_next m hk)).mul ((measurable_pi_apply j).comp (hbm_next m hk))
      have hi_m : Measurable[M.F' m] (fun ω => Mmat m ω +
          Matrix.vecMulVec (M.b (m + 1) (M.a (m + 1) ω) ω) (M.b (m + 1) (M.a (m + 1) ω) ω)) :=
        @measurable_pi_lambda Ω (Fin d) (fun _ => Fin d → ℝ) (M.F' m) _ _ fun i =>
          @measurable_pi_lambda Ω (Fin d) (fun _ => ℝ) (M.F' m) _ _ fun j =>
            ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (ih (by omega)))).add
              ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hmat_add))
      exact hi_m.mono (M.F'.mono (Nat.le_succ m)) le_rfl
  let bad : ℕ → Set Ω := fun k => {ω | Z k ω > ENNReal.ofReal (1 / δ')}
  let firstBad : ℕ → Set Ω := fun k => bad k ∩ ⋂ j < k, (bad j)ᶜ
  let allGood : ℕ → Set Ω := fun k => ⋂ j ≤ k, (bad j)ᶜ
  have hZ_meas : ∀ k, k ≤ T → Measurable[M.F' k] (Z k) := by
    intro k hk; have h1 := hM_meas k hk; have h2 := hξ_meas k hk
    have hdet : Measurable[M.F' k] (fun ω => (Mmat k ω).det) :=
      continuous_id.matrix_det.measurable.comp h1
    have hinv : Measurable[M.F' k] (fun ω => (Mmat k ω)⁻¹) := measurable_matrix_inv.comp h1
    have hq : Measurable[M.F' k] (fun ω => symQuadForm (Mmat k ω)⁻¹ (ξ k ω)) := by
      unfold symQuadForm dotProduct Matrix.mulVec
      exact Finset.measurable_sum _ fun i _ =>
        ((measurable_pi_apply i).comp h2).mul
          (Finset.measurable_sum _ fun j _ =>
            ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hinv)).mul
              ((measurable_pi_apply j).comp h2))
    exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_sqrt.measurable.comp hdet).inv.mul (Real.continuous_exp.measurable.comp (hq.div_const _)))
  have hbad_meas : ∀ k, k ≤ T → MeasurableSet[M.F' k] (bad k) := fun k hk =>
    measurableSet_lt measurable_const (hZ_meas k hk)
  have hallGood_meas : ∀ k, k ≤ T → MeasurableSet[M.F' k] (allGood k) := fun k hk =>
    MeasurableSet.biInter (Set.to_countable _) fun j hj =>
      M.F'.mono hj _ (hbad_meas j (le_trans hj hk)).compl
  have hfirst_meas : ∀ k, k ≤ T → MeasurableSet[M.F' k] (firstBad k) := fun k hk =>
    (hbad_meas k hk).inter (MeasurableSet.biInter (Set.to_countable _) fun j hj =>
      M.F'.mono (le_of_lt hj) _ (hbad_meas j (le_trans (le_of_lt hj) hk)).compl)
  have hW_step : ∀ u : Fin d → ℝ, ∀ k, k ≤ T →
      ∫⁻ ω in allGood k, W u k ω ∂P + ∑ j ∈ Finset.range (k + 1), ∫⁻ ω in firstBad j, W u j ω ∂P ≤ 1 := by
    intro u k hk; induction k with
    | zero =>
      have hW0 : ∀ ω, W u 0 ω = 1 := fun ω => by simp [W, ξ, Mmat, tsDesignMat, symQuadForm]
      simp only [Nat.zero_add, Finset.sum_range_one, hW0, setLIntegral_one]
      have hdisj : Disjoint (allGood 0) (firstBad 0) :=
        Set.disjoint_left.mpr fun ω h1 h2 => (Set.mem_iInter₂.mp h1 0 le_rfl) h2.1
      have hunion : allGood 0 ∪ firstBad 0 = Set.univ := by
        ext ω; simp only [allGood, firstBad, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_inter_iff, Set.mem_univ, iff_true]
        by_cases hb : ω ∈ bad 0
        · right; exact ⟨hb, fun j hj => absurd hj (by omega)⟩
        · left; intro j hj; exact (Nat.le_zero.mp hj) ▸ hb
      rw [← measure_union hdisj (M.F'.le 0 _ (hfirst_meas 0 hk)), hunion, measure_univ]
    | succ m ih =>
      have hsplit : allGood m = allGood (m + 1) ∪ firstBad (m + 1) := by
        ext ω; simp only [allGood, firstBad, Set.mem_union, Set.mem_iInter, Set.mem_compl_iff,
          Set.mem_inter_iff]
        by_cases hb : ω ∈ bad (m + 1)
        · exact ⟨fun hm => Or.inr ⟨hb, fun j hj => hm j (by omega)⟩,
            fun h => h.elim (fun h1 => absurd hb (h1 (m + 1) le_rfl))
              (fun h2 j hj => h2.2 j (by omega))⟩
        · exact ⟨fun hm => Or.inl fun j hj => (eq_or_lt_of_le hj).elim (fun e => e ▸ hb) (fun hlt => hm j (by omega)),
            fun h => h.elim (fun h1 j hj => h1 j (by omega)) (fun h2 => absurd h2.1 hb)⟩
      have hdisj : Disjoint (allGood (m + 1)) (firstBad (m + 1)) :=
        Set.disjoint_left.mpr fun ω h1 h2 => (Set.mem_iInter₂.mp h1 (m + 1) le_rfl) h2.1
      let lamU : Ω → ℝ := fun ω => dotProduct u (M.b (m + 1) (M.a (m + 1) ω) ω) / R
      let ηU : Ω → ℝ := fun ω => M.r (m + 1) (M.a (m + 1) ω) ω - dotProduct (M.b (m + 1) (M.a (m + 1) ω) ω) M.μ
      have hlamU_meas : Measurable[M.F' m] lamU :=
        (Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp (hbm_next m hk))).div_const R
      have hηU_meas : Measurable ηU :=
        ((M.hr_obs_meas' (m + 1) (by omega) hk).mono (M.F'.le (m + 1)) le_rfl).sub
          (Finset.measurable_sum _ fun j _ =>
            ((measurable_pi_apply j).comp ((hbm_next m hk).mono (M.F'.le m) le_rfl)).mul measurable_const)
      have hW_mul : ∀ ω, W u (m + 1) ω =
          W u m ω * ENNReal.ofReal (Real.exp (lamU ω * ηU ω - (lamU ω) ^ 2 * R ^ 2 / 2)) := by
        intro ω; unfold W; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2
        have hxi : dotProduct u (ξ (m + 1) ω) =
            dotProduct u (ξ m ω) + ηU ω * dotProduct u (M.b (m + 1) (M.a (m + 1) ω) ω) := by
          simp only [ξ, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), dotProduct_add,
            dotProduct_smul, smul_eq_mul, ηU]
        have hM_step : symQuadForm (Mmat (m + 1) ω - 1) u =
            symQuadForm (Mmat m ω - 1) u + (dotProduct u (M.b (m + 1) (M.a (m + 1) ω) ω)) ^ 2 := by
          have : Mmat (m + 1) ω - 1 = (Mmat m ω - 1) +
              Matrix.vecMulVec (M.b (m + 1) (M.a (m + 1) ω) ω) (M.b (m + 1) (M.a (m + 1) ω) ω) := by
            ext i j; simp only [Mmat, tsDesignMat, Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1),
              Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply]; ring
          rw [this, symQuadForm, Matrix.add_mulVec, dotProduct_add]; congr 1
          simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, pow_two]
          calc ∑ i, u i * ∑ j, M.b (m + 1) (M.a (m + 1) ω) ω i * M.b (m + 1) (M.a (m + 1) ω) ω j * u j
              = ∑ i, (u i * M.b (m + 1) (M.a (m + 1) ω) ω i) * ∑ j, u j * M.b (m + 1) (M.a (m + 1) ω) ω j := by
                  congr 1; ext i; rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext j; ring
            _ = (∑ i, u i * M.b (m + 1) (M.a (m + 1) ω) ω i) * ∑ j, u j * M.b (m + 1) (M.a (m + 1) ω) ω j := by
                  rw [← Finset.sum_mul]
        rw [hxi, hM_step]; simp only [lamU]; field_simp [hR.ne']; ring
      have hWm_meas : Measurable[M.F' m] (W u m) := by
        have h1 := hξ_meas m (by omega); have h2 := hM_meas m (by omega)
        unfold W symQuadForm dotProduct Matrix.mulVec
        exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (((Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp h1)).div_const R).sub
           ((Finset.measurable_sum _ fun i _ => measurable_const.mul
             (Finset.measurable_sum _ fun j _ =>
               ((((measurable_pi_apply j).comp ((measurable_pi_apply i).comp h2)).sub measurable_const)).mul
                 measurable_const)).div_const 2)))
      have hstep : ∫⁻ ω in allGood m, W u (m + 1) ω ∂P ≤ ∫⁻ ω in allGood m, W u m ω ∂P := by
        simp_rw [hW_mul]
        exact lintegral_mul_subGaussian P ⟨M.F' m, M.F'.le m⟩ hηU_meas
          (by simpa using M.hη_sg (m + 1) (by omega) hk) hlamU_meas hWm_meas (hallGood_meas m (by omega))
      rw [Finset.sum_range_succ]
      calc ∫⁻ ω in allGood (m + 1), W u (m + 1) ω ∂P +
            (∑ j ∈ Finset.range (m + 1), ∫⁻ ω in firstBad j, W u j ω ∂P +
              ∫⁻ ω in firstBad (m + 1), W u (m + 1) ω ∂P)
          = (∫⁻ ω in allGood (m + 1), W u (m + 1) ω ∂P +
              ∫⁻ ω in firstBad (m + 1), W u (m + 1) ω ∂P) +
            ∑ j ∈ Finset.range (m + 1), ∫⁻ ω in firstBad j, W u j ω ∂P := by ring
        _ = ∫⁻ ω in allGood m, W u (m + 1) ω ∂P +
            ∑ j ∈ Finset.range (m + 1), ∫⁻ ω in firstBad j, W u j ω ∂P := by
              rw [hsplit, lintegral_union (M.F'.le (m + 1) _ (hfirst_meas (m + 1) hk)) hdisj]
        _ ≤ ∫⁻ ω in allGood m, W u m ω ∂P +
            ∑ j ∈ Finset.range (m + 1), ∫⁻ ω in firstBad j, W u j ω ∂P := add_le_add_left hstep _
        _ ≤ 1 := ih (by omega)
  have hsum_Z : ∑ j ∈ Finset.range (T + 1), ∫⁻ ω in firstBad j, Z j ω ∂P ≤ 1 := by
    have htonelli : ∀ j ≤ T, ∫⁻ ω in firstBad j, Z j ω ∂P =
        ∫⁻ u : Fin d → ℝ, ∫⁻ ω in firstBad j, W u j ω ∂P ∂(stdGaussVec d) := by
      intro j hj; simp_rw [← hZ_eq j]
      have h1 := (hξ_meas j hj).mono (M.F'.le j) le_rfl
      have h2 := (hM_meas j hj).mono (M.F'.le j) le_rfl
      have hW_joint : Measurable (Function.uncurry fun ω u => W u j ω) := by
        unfold Function.uncurry W symQuadForm dotProduct Matrix.mulVec
        exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
            ((measurable_pi_apply i).comp (h1.comp measurable_fst))).div_const R).sub
           ((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_snd).mul
             (Finset.measurable_sum _ fun c _ =>
               ((((measurable_pi_apply c).comp ((measurable_pi_apply i).comp (h2.comp measurable_fst))).sub
                 measurable_const)).mul ((measurable_pi_apply c).comp measurable_snd))).div_const 2)))
      exact lintegral_lintegral_swap hW_joint.aemeasurable
    calc ∑ j ∈ Finset.range (T + 1), ∫⁻ ω in firstBad j, Z j ω ∂P
        = ∑ j ∈ Finset.range (T + 1), ∫⁻ u : Fin d → ℝ, ∫⁻ ω in firstBad j, W u j ω ∂P ∂(stdGaussVec d) :=
            Finset.sum_congr rfl fun j hj => htonelli j (by have := Finset.mem_range.mp hj; omega)
      _ = ∫⁻ u : Fin d → ℝ, ∑ j ∈ Finset.range (T + 1), ∫⁻ ω in firstBad j, W u j ω ∂P ∂(stdGaussVec d) := by
            have hlin : ∀ (S : Finset ℕ), (∀ j ∈ S, j ≤ T) →
                ∑ j ∈ S, ∫⁻ u : Fin d → ℝ, ∫⁻ ω in firstBad j, W u j ω ∂P ∂(stdGaussVec d) =
                ∫⁻ u : Fin d → ℝ, ∑ j ∈ S, ∫⁻ ω in firstBad j, W u j ω ∂P ∂(stdGaussVec d) := by
              intro S hS; induction S using Finset.induction_on with
              | empty => simp
              | @insert a S' ha ihS =>
                rw [Finset.sum_insert ha, ihS (fun j hj => hS j (Finset.mem_insert_of_mem hj))]
                have hm_a : Measurable (fun u : Fin d → ℝ => ∫⁻ ω in firstBad a, W u a ω ∂P) := by
                  have h1 := (hξ_meas a (hS a (Finset.mem_insert_self a S'))).mono (M.F'.le a) le_rfl
                  have h2 := (hM_meas a (hS a (Finset.mem_insert_self a S'))).mono (M.F'.le a) le_rfl
                  have hW_joint : Measurable (Function.uncurry fun u ω => W u a ω) := by
                    unfold Function.uncurry W symQuadForm dotProduct Matrix.mulVec
                    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                      (((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul
                        ((measurable_pi_apply i).comp (h1.comp measurable_snd))).div_const R).sub
                       ((Finset.measurable_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst).mul
                         (Finset.measurable_sum _ fun c _ =>
                           ((((measurable_pi_apply c).comp ((measurable_pi_apply i).comp (h2.comp measurable_snd))).sub
                             measurable_const)).mul ((measurable_pi_apply c).comp measurable_fst))).div_const 2)))
                  exact hW_joint.lintegral_prod_right'
                have hstep' := (lintegral_add_left (μ := stdGaussVec d)
                  (f := fun u : Fin d → ℝ => ∫⁻ ω in firstBad a, W u a ω ∂P)
                  hm_a (fun u => ∑ j ∈ S', ∫⁻ ω in firstBad j, W u j ω ∂P)).symm
                rw [hstep']; congr 1; ext u; rw [Finset.sum_insert ha]
            exact hlin (Finset.range (T + 1)) (fun j hj => by have := Finset.mem_range.mp hj; omega)
      _ ≤ ∫⁻ _ : Fin d → ℝ, (1 : ℝ≥0∞) ∂(stdGaussVec d) :=
            lintegral_mono fun u => le_trans le_add_self (hW_step u T le_rfl)
      _ = 1 := by simp
  have hdisj_f : Pairwise (fun j1 j2 : ℕ => Disjoint (firstBad j1) (firstBad j2)) := by
    intro j1 j2 hne; rw [Set.disjoint_left]; intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Set.mem_iInter₂.mp h2.2 j1 hlt) h1.1
    · exact (Set.mem_iInter₂.mp h1.2 j2 hgt) h2.1
  have hP_bad : P (⋃ j ∈ Finset.range (T + 1), firstBad j) ≤ ENNReal.ofReal δ' := by
    have hmul : ENNReal.ofReal (1 / δ') * ∑ j ∈ Finset.range (T + 1), P (firstBad j) ≤ 1 := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.range (T + 1), ENNReal.ofReal (1 / δ') * P (firstBad j)
          = ∑ j ∈ Finset.range (T + 1), ∫⁻ _ in firstBad j, ENNReal.ofReal (1 / δ') ∂P := by
              congr 1; ext j; rw [setLIntegral_const]
        _ ≤ ∑ j ∈ Finset.range (T + 1), ∫⁻ ω in firstBad j, Z j ω ∂P :=
              Finset.sum_le_sum fun j hj =>
                setLIntegral_mono_ae' (M.F'.le j _ (hfirst_meas j (by have := Finset.mem_range.mp hj; omega)))
                  (Filter.Eventually.of_forall fun ω hω => le_of_lt hω.1)
        _ ≤ 1 := hsum_Z
    rw [measure_biUnion_finset (fun _ _ _ _ hab => hdisj_f hab)
      (fun j hj => M.F'.le j _ (hfirst_meas j (by have := Finset.mem_range.mp hj; omega)))]
    calc ∑ j ∈ Finset.range (T + 1), P (firstBad j)
        = ENNReal.ofReal δ' * (ENNReal.ofReal (1 / δ') * ∑ j ∈ Finset.range (T + 1), P (firstBad j)) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hδ'0.le, mul_one_div_cancel hδ'0.ne',
              ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal δ' * 1 := mul_le_mul_of_nonneg_left hmul bot_le
      _ = ENNReal.ofReal δ' := mul_one _
  have hsub : {ω | ∃ t, 1 ≤ t ∧ t ≤ T ∧ ∃ i : Fin N,
      |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| >
        (R * Real.sqrt ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (1 / δ')) + 1) *
          tsS M t i ω} ⊆ ⋃ j ∈ Finset.range (T + 1), firstBad j := by
    intro ω ⟨t, ht1, htT, i, hi⟩
    have hbad_t : ω ∈ bad (t - 1) := by
      by_contra hnot; simp only [bad, Set.mem_setOf_eq, not_lt] at hnot
      have hdet_le : (Mmat (t - 1) ω).det ≤ (t : ℝ) ^ d := by
        have htr_le : (Mmat (t - 1) ω).trace ≤ (d : ℝ) + ((t - 1 : ℕ) : ℝ) := by
          simp only [Mmat, show t - 1 + 1 = t by omega, tsDesignMat, Matrix.trace_add,
            Matrix.trace_one, Fintype.card_fin, Matrix.trace_sum]
          have : ∑ τ ∈ Finset.Ico 1 t,
              (Matrix.vecMulVec (M.b τ (M.a τ ω) ω) (M.b τ (M.a τ ω) ω)).trace ≤ ((t - 1 : ℕ) : ℝ) := by
            calc ∑ τ ∈ Finset.Ico 1 t, (Matrix.vecMulVec (M.b τ (M.a τ ω) ω) (M.b τ (M.a τ ω) ω)).trace
                = ∑ τ ∈ Finset.Ico 1 t, dotProduct (M.b τ (M.a τ ω) ω) (M.b τ (M.a τ ω) ω) := by
                    apply Finset.sum_congr rfl; intro τ _; simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
              _ ≤ ∑ _ ∈ Finset.Ico 1 t, (1 : ℝ) := Finset.sum_le_sum fun τ hτ => by
                    rw [Finset.mem_Ico] at hτ; exact M.hb_norm τ hτ.1 (by omega) _ ω
              _ = ((t - 1 : ℕ) : ℝ) := by simp [Nat.card_Ico]
          linarith
        have hsub' : (d : ℝ) + ((t - 1 : ℕ) : ℝ) ≤ (d : ℝ) * (t : ℝ) := by
          have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast M.hd
          have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
          have ht1' : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub ht1, Nat.cast_one]
          rw [ht1']; nlinarith
        haveI : Nonempty (Fin d) := ⟨⟨0, M.hd⟩⟩
        calc (Mmat (t - 1) ω).det
            ≤ ((Mmat (t - 1) ω).trace / (d : ℝ)) ^ d := posDef_det_le_trace_div_pow M.hd (hM_pd (t - 1) ω)
          _ ≤ (((d : ℝ) * (t : ℝ)) / (d : ℝ)) ^ d :=
              pow_le_pow_left₀ (div_nonneg (hM_pd (t - 1) ω).trace_pos.le (by positivity))
                (div_le_div_of_nonneg_right (le_trans htr_le hsub') (by positivity)) d
          _ = (t : ℝ) ^ d := by rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr M.hd).ne']
      have hdet_pos : 0 < (Mmat (t - 1) ω).det := (hM_pd (t - 1) ω).det_pos
      have hZ_real : (Real.sqrt (Mmat (t - 1) ω).det)⁻¹ *
          Real.exp (symQuadForm (Mmat (t - 1) ω)⁻¹ (ξ (t - 1) ω) / (2 * R ^ 2)) ≤ 1 / δ' :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnot
      have hnorm_sq : symQuadForm (Mmat (t - 1) ω)⁻¹ (ξ (t - 1) ω) ≤
          R ^ 2 * ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (1 / δ')) := by
        have h1 : Real.exp (symQuadForm (Mmat (t - 1) ω)⁻¹ (ξ (t - 1) ω) / (2 * R ^ 2)) ≤
            Real.sqrt (Mmat (t - 1) ω).det / δ' := by
          have := mul_le_mul_of_nonneg_left hZ_real (Real.sqrt_pos.mpr hdet_pos).le
          rwa [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hdet_pos).ne', one_mul, mul_one_div] at this
        have h2 : Real.sqrt (Mmat (t - 1) ω).det ≤ (t : ℝ) ^ ((d : ℝ) / 2) := by
          calc Real.sqrt (Mmat (t - 1) ω).det ≤ Real.sqrt ((t : ℝ) ^ d) := Real.sqrt_le_sqrt hdet_le
            _ = ((t : ℝ) ^ d) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
            _ = (t : ℝ) ^ ((d : ℝ) / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
        have h3 := Real.log_le_log (Real.exp_pos _) (le_trans h1 (div_le_div_of_nonneg_right h2 hδ'0.le))
        rw [Real.log_exp, div_eq_mul_inv (a := (t : ℝ) ^ ((d : ℝ) / 2)), Real.log_mul (by positivity) (by positivity),
          Real.log_rpow (by positivity), show (δ' : ℝ)⁻¹ = 1 / δ' by rw [one_div]] at h3
        have hmul := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * R ^ 2)
        have hl : 2 * R ^ 2 * (symQuadForm (Mmat (t - 1) ω)⁻¹ (ξ (t - 1) ω) / (2 * R ^ 2)) =
            symQuadForm (Mmat (t - 1) ω)⁻¹ (ξ (t - 1) ω) := by field_simp [hR.ne']
        linarith
      have hM_eq : Mmat (t - 1) ω = tsDesignMat M.b M.a t ω := by
        simp [Mmat, show t - 1 + 1 = t by omega]
      have hnorm_le : symNorm (tsDesignMat M.b M.a t ω)⁻¹ (ξ (t - 1) ω) ≤
          R * Real.sqrt ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (1 / δ')) := by
        rw [← hM_eq]; unfold symNorm
        rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (sq_nonneg R)]; exact Real.sqrt_le_sqrt hnorm_sq
      have hdiff_eq : tsMuHat M.b M.r M.a t ω - M.μ =
          (tsDesignMat M.b M.a t ω)⁻¹.mulVec (ξ (t - 1) ω - M.μ) := by
        have hsum_eq : ∑ τ ∈ Finset.Ico 1 t, (M.r τ (M.a τ ω) ω) • M.b τ (M.a τ ω) ω =
            ξ (t - 1) ω + (tsDesignMat M.b M.a t ω - 1).mulVec M.μ := by
          have hI : Finset.Icc 1 (t - 1) = Finset.Ico 1 t := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          simp only [ξ, hI, tsDesignMat, add_sub_cancel_left, Matrix.sum_mulVec, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro τ _; ext j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct]
          have : ∑ k : Fin d, M.b τ (M.a τ ω) ω j * M.b τ (M.a τ ω) ω k * M.μ k =
              (∑ k : Fin d, M.b τ (M.a τ ω) ω k * M.μ k) * M.b τ (M.a τ ω) ω j := by
            rw [Finset.sum_mul]; congr 1; ext k; ring
          rw [this]; ring
        unfold tsMuHat
        rw [hsum_eq, Matrix.mulVec_add, Matrix.mulVec_mulVec, mul_sub, mul_one,
          Matrix.nonsing_inv_mul _ (designMat_posDef M.b M.a t ω).det_pos.ne'.isUnit,
          Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
        ext j; simp only [Pi.sub_apply, Pi.add_apply]; ring
      have hmu_norm : symNorm (tsDesignMat M.b M.a t ω)⁻¹ M.μ ≤ 1 := by
        unfold symNorm; rw [Real.sqrt_le_one]
        exact le_trans (posDef_ge_one_inv_quadForm_le (designMat_posDef M.b M.a t ω)
          (designMat_quadForm_ge M.b M.a t ω) M.μ).2 M.hμ
      have hcs : |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| ≤
          tsS M t i ω * (symNorm (tsDesignMat M.b M.a t ω)⁻¹ (ξ (t - 1) ω) +
            symNorm (tsDesignMat M.b M.a t ω)⁻¹ M.μ) := by
        rw [← dotProduct_sub, hdiff_eq, show ξ (t - 1) ω - M.μ = ξ (t - 1) ω + -M.μ by abel]
        have h1 := posDef_cauchy_schwarz (posDef_inv_posDef (designMat_posDef M.b M.a t ω))
          (M.b t i ω) (ξ (t - 1) ω + -M.μ)
        have h2 := posDef_triangle (posDef_inv_posDef (designMat_posDef M.b M.a t ω))
          (ξ (t - 1) ω) (-M.μ)
        rw [show symNorm (tsDesignMat M.b M.a t ω)⁻¹ (-M.μ) = symNorm (tsDesignMat M.b M.a t ω)⁻¹ M.μ by
          simp [symNorm, symQuadForm, Matrix.mulVec_neg]] at h2
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
      nlinarith [show 0 ≤ tsS M t i ω from Real.sqrt_nonneg _]
    have hex : ∃ j, j ≤ T ∧ ω ∈ bad j := ⟨t - 1, by omega, hbad_t⟩
    classical
    let j0 := Nat.find hex
    have hj0_le : j0 ≤ T := (Nat.find_spec hex).1
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hj0_le)) ⟨(Nat.find_spec hex).2, ?_⟩
    exact Set.mem_iInter₂.mpr fun j hj hbj => Nat.find_min hex hj ⟨le_trans hj.le hj0_le, hbj⟩
  calc P.real _ ≤ P.real (⋃ j ∈ Finset.range (T + 1), firstBad j) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ (ENNReal.ofReal δ').toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP_bad
    _ = δ' := ENNReal.toReal_ofReal hδ'0.le

private lemma exp_neg_le_one_sub_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x / 2 := by
  have hcv := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
    hx0 (by linarith : 0 ≤ 1 - x) (by ring : x + (1 - x) = 1)
  simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at hcv
  have he : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by have := Real.exp_one_gt_d9; linarith)
  nlinarith

private lemma mult_chernoff_bound {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (u : ℕ → Ω → ℝ) (t0 T : ℕ) (ht0 : 1 ≤ t0) (a : ℝ) (ha : 0 ≤ a)
    (hu_meas : ∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[F t] (u t))
    (hu_bd : ∀ t, t0 ≤ t → t ≤ T → ∀ ω, 0 ≤ u t ω ∧ u t ω ≤ 1) :
    P.real {ω | ∑ t ∈ Finset.Icc t0 T, (P[u t | F (t - 1)] ω - 2 * u t ω) ≥ 2 * a} ≤
      Real.exp (-a) := by
  haveI : ∀ k, SigmaFinite (P.trim (F.le k)) := fun k => (isFiniteMeasure_trim (F.le k)).toSigmaFinite
  have hprev_bd : ∀ t, t0 ≤ t → t ≤ T → ∀ᵐ ω ∂P, 0 ≤ P[u t | F (t - 1)] ω ∧ P[u t | F (t - 1)] ω ≤ 1 := by
    intro t ht1 ht2
    have hui : Integrable (u t) P :=
      (integrable_const (1 : ℝ)).mono' ((hu_meas t ht1 ht2).mono (F.le t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hu_bd t ht1 ht2 ω).1]; exact (hu_bd t ht1 ht2 ω).2)
    have hlo := condExp_mono (m := F (t - 1)) (integrable_const (0 : ℝ)) hui (Filter.Eventually.of_forall fun ω => (hu_bd t ht1 ht2 ω).1)
    have hhi := condExp_mono (m := F (t - 1)) hui (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun ω => (hu_bd t ht1 ht2 ω).2)
    rw [condExp_const (F.le _) (0 : ℝ)] at hlo; rw [condExp_const (F.le _) (1 : ℝ)] at hhi
    exact hlo.and hhi
  have hstep_int : ∀ k, t0 ≤ k → k ≤ T →
      ∫ ω, Real.exp ((1 / 2 : ℝ) * ∑ t ∈ Finset.Icc t0 k, (P[u t | F (t - 1)] ω - 2 * u t ω)) ∂P ≤ 1 := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base =>
      have hui : Integrable (u t0) P :=
        (integrable_const (1 : ℝ)).mono' ((hu_meas t0 le_rfl hk2).mono (F.le t0)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hu_bd t0 le_rfl hk2 ω).1]; exact (hu_bd t0 le_rfl hk2 ω).2)
      have hint_e : Integrable (fun ω => Real.exp (-(u t0 ω))) P :=
        (integrable_const (1 : ℝ)).mono'
          (Real.continuous_exp.comp_stronglyMeasurable ((hu_meas t0 le_rfl hk2).neg.mono (F.le t0))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by linarith [(hu_bd t0 le_rfl hk2 ω).1]))
      have hce_le : P[fun ω => Real.exp (-(u t0 ω)) | F (t0 - 1)] ≤ᵐ[P]
          fun ω => 1 - P[u t0 | F (t0 - 1)] ω / 2 := by
        have h1 := condExp_mono (m := F (t0 - 1)) hint_e ((integrable_const 1).sub (hui.div_const 2))
          (Filter.Eventually.of_forall fun ω => exp_neg_le_one_sub_half (hu_bd t0 le_rfl hk2 ω).1 (hu_bd t0 le_rfl hk2 ω).2)
        have h2 := condExp_sub (integrable_const (1 : ℝ)) (hui.div_const 2) (F (t0 - 1))
        have hd : (fun ω' => u t0 ω' / 2) = (1 / 2 : ℝ) • u t0 := by
          ext ω'; simp only [Pi.smul_apply, smul_eq_mul]; ring
        have h3 : P[fun ω => u t0 ω / 2 | F (t0 - 1)] =ᵐ[P]
            fun ω => (1 / 2 : ℝ) * P[u t0 | F (t0 - 1)] ω := by
          rw [hd]
          filter_upwards [condExp_smul (1 / 2 : ℝ) (u t0) (F (t0 - 1)) (μ := P)] with ω hω
          simpa only [Pi.smul_apply, smul_eq_mul] using hω
        have hc1 : P[fun _ : Ω => (1 : ℝ) | F (t0 - 1)] = fun _ => (1 : ℝ) := condExp_const (F.le _) 1
        filter_upwards [h1, h2, h3] with ω ha' hb' hc'
        simp only [Pi.sub_apply, hc1] at hb'; linarith
      simp only [Finset.Icc_self, Finset.sum_singleton]
      rw [show (fun ω => Real.exp ((1 / 2 : ℝ) * (P[u t0 | F (t0 - 1)] ω - 2 * u t0 ω))) =
          fun ω => Real.exp (P[u t0 | F (t0 - 1)] ω / 2) * Real.exp (-(u t0 ω)) by
        ext ω; rw [← Real.exp_add]; congr 1; ring]
      have hsm_c : StronglyMeasurable[F (t0 - 1)] (fun ω => Real.exp (P[u t0 | F (t0 - 1)] ω / 2)) :=
        Real.continuous_exp.comp_stronglyMeasurable
          (by simpa [div_eq_mul_inv] using stronglyMeasurable_condExp.mul_const (2⁻¹ : ℝ))
      have hint_prod : Integrable (fun ω => Real.exp (P[u t0 | F (t0 - 1)] ω / 2) * Real.exp (-(u t0 ω))) P :=
        (integrable_const (Real.exp (1 / 2))).mono'
          ((hsm_c.mono (F.le _)).mul (Real.continuous_exp.comp_stronglyMeasurable ((hu_meas t0 le_rfl hk2).neg.mono (F.le t0)))).aestronglyMeasurable
          (by filter_upwards [hprev_bd t0 le_rfl hk2] with ω hω
              rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
              have h1 := Real.exp_le_exp.mpr (by linarith [hω.2] : P[u t0 | F (t0 - 1)] ω / 2 ≤ 1 / 2)
              have h2 := Real.exp_le_one_iff.mpr (by linarith [(hu_bd t0 le_rfl hk2 ω).1] : -(u t0 ω) ≤ 0)
              calc Real.exp (P[u t0 | F (t0 - 1)] ω / 2) * Real.exp (-(u t0 ω))
                  ≤ Real.exp (1 / 2) * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
                _ = Real.exp (1 / 2) := mul_one _)
      have hpull : P[fun ω => Real.exp (P[u t0 | F (t0 - 1)] ω / 2) * Real.exp (-(u t0 ω)) | F (t0 - 1)] =ᵐ[P]
          fun ω => Real.exp (P[u t0 | F (t0 - 1)] ω / 2) * P[fun ω' => Real.exp (-(u t0 ω')) | F (t0 - 1)] ω :=
        condExp_mul_of_stronglyMeasurable_left hsm_c hint_prod hint_e
      rw [← integral_condExp (μ := P) (F.le (t0 - 1)), integral_congr_ae hpull]
      calc ∫ ω, Real.exp (P[u t0 | F (t0 - 1)] ω / 2) * P[fun ω' => Real.exp (-(u t0 ω')) | F (t0 - 1)] ω ∂P
          ≤ ∫ _ : Ω, (1 : ℝ) ∂P := by
              apply integral_mono_ae (integrable_condExp.congr hpull) (integrable_const 1)
              filter_upwards [hce_le] with ω hω
              calc _ ≤ Real.exp (P[u t0 | F (t0 - 1)] ω / 2) * (1 - P[u t0 | F (t0 - 1)] ω / 2) :=
                      mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
                _ ≤ Real.exp (P[u t0 | F (t0 - 1)] ω / 2) * Real.exp (-(P[u t0 | F (t0 - 1)] ω / 2)) :=
                      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(P[u t0 | F (t0 - 1)] ω / 2))]) (Real.exp_pos _).le
                _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ = 1 := by simp
    | succ m hm ih =>
      have hui : Integrable (u (m + 1)) P :=
        (integrable_const (1 : ℝ)).mono' ((hu_meas (m + 1) (by omega) hk2).mono (F.le _)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hu_bd (m + 1) (by omega) hk2 ω).1]; exact (hu_bd (m + 1) (by omega) hk2 ω).2)
      have hint_e : Integrable (fun ω => Real.exp (-(u (m + 1) ω))) P :=
        (integrable_const (1 : ℝ)).mono'
          (Real.continuous_exp.comp_stronglyMeasurable ((hu_meas (m + 1) (by omega) hk2).neg.mono (F.le _))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by linarith [(hu_bd (m + 1) (by omega) hk2 ω).1]))
      have hce_le : P[fun ω => Real.exp (-(u (m + 1) ω)) | F m] ≤ᵐ[P]
          fun ω => 1 - P[u (m + 1) | F m] ω / 2 := by
        have h1 := condExp_mono (m := F m) hint_e ((integrable_const 1).sub (hui.div_const 2))
          (Filter.Eventually.of_forall fun ω => exp_neg_le_one_sub_half (hu_bd (m + 1) (by omega) hk2 ω).1 (hu_bd (m + 1) (by omega) hk2 ω).2)
        have h2 := condExp_sub (integrable_const (1 : ℝ)) (hui.div_const 2) (F m)
        have hd : (fun ω' => u (m + 1) ω' / 2) = (1 / 2 : ℝ) • u (m + 1) := by
          ext ω'; simp only [Pi.smul_apply, smul_eq_mul]; ring
        have h3 : P[fun ω => u (m + 1) ω / 2 | F m] =ᵐ[P]
            fun ω => (1 / 2 : ℝ) * P[u (m + 1) | F m] ω := by
          rw [hd]
          filter_upwards [condExp_smul (1 / 2 : ℝ) (u (m + 1)) (F m) (μ := P)] with ω hω
          simpa only [Pi.smul_apply, smul_eq_mul] using hω
        have hc1 : P[fun _ : Ω => (1 : ℝ) | F m] = fun _ => (1 : ℝ) := condExp_const (F.le m) 1
        filter_upwards [h1, h2, h3] with ω ha' hb' hc'
        simp only [Pi.sub_apply, hc1] at hb'; linarith
      let prev : Ω → ℝ := fun ω =>
        Real.exp ((1 / 2 : ℝ) * ∑ t ∈ Finset.Icc t0 m, (P[u t | F (t - 1)] ω - 2 * u t ω))
      have hsum_m : StronglyMeasurable[F m] (fun ω => ∑ t ∈ Finset.Icc t0 m, (P[u t | F (t - 1)] ω - 2 * u t ω)) := by
        refine Finset.stronglyMeasurable_fun_sum (Finset.Icc t0 m) fun t ht => ?_
        have htm := Finset.mem_Icc.mp ht
        have hcm : StronglyMeasurable[F m] (fun ω => P[u t | F (t - 1)] ω) :=
          (stronglyMeasurable_condExp (μ := P) (m := F (t - 1)) (f := u t)).mono (F.mono (by omega))
        exact hcm.sub (((hu_meas t htm.1 (by omega)).mono (F.mono htm.2)).const_mul 2)
      have hprev_meas : StronglyMeasurable[F m] prev :=
        Real.continuous_exp.comp_stronglyMeasurable (hsum_m.const_mul (1 / 2 : ℝ))
      have hprev_bd_all : ∀ᵐ ω ∂P, prev ω ≤ Real.exp (((m - t0 + 1 : ℕ) : ℝ) / 2) := by
        have hall : ∀ᵐ ω ∂P, ∀ t ∈ (Finset.Icc t0 m : Set ℕ), P[u t | F (t - 1)] ω ≤ 1 :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun t ht => by
            have htm := Finset.mem_Icc.mp ht
            filter_upwards [hprev_bd t htm.1 (by omega)] with ω hω; exact hω.2
        filter_upwards [hall] with ω hω; apply Real.exp_le_exp.mpr
        have hcard : ((Finset.Icc t0 m).card : ℝ) = ((m - t0 + 1 : ℕ) : ℝ) := by
          rw [Nat.card_Icc]; congr 1; omega
        have : ∑ t ∈ Finset.Icc t0 m, (P[u t | F (t - 1)] ω - 2 * u t ω) ≤ ((m - t0 + 1 : ℕ) : ℝ) := by
          calc _ ≤ ∑ _ ∈ Finset.Icc t0 m, (1 : ℝ) := Finset.sum_le_sum fun t ht => by
                  linarith [hω t ht, (hu_bd t (Finset.mem_Icc.mp ht).1 (by have := (Finset.mem_Icc.mp ht).2; omega) ω).1]
            _ = ((Finset.Icc t0 m).card : ℝ) := by simp
            _ = ((m - t0 + 1 : ℕ) : ℝ) := hcard
        linarith
      have hsm_l : StronglyMeasurable[F m] (fun ω => prev ω * Real.exp (P[u (m + 1) | F m] ω / 2)) :=
        hprev_meas.mul (Real.continuous_exp.comp_stronglyMeasurable
          (by simpa only [div_eq_mul_inv] using (stronglyMeasurable_condExp (μ := P) (m := F m) (f := u (m + 1))).mul_const (2⁻¹ : ℝ)))
      have hint_prev : Integrable prev P :=
        (integrable_const (Real.exp (((m - t0 + 1 : ℕ) : ℝ) / 2))).mono'
          (hprev_meas.mono (F.le m)).aestronglyMeasurable
          (by filter_upwards [hprev_bd_all] with ω hω; rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hω)
      have hint_prod : Integrable (fun ω => (prev ω * Real.exp (P[u (m + 1) | F m] ω / 2)) *
          Real.exp (-(u (m + 1) ω))) P :=
        (integrable_const (Real.exp (((m - t0 + 1 : ℕ) : ℝ) / 2) * Real.exp (1 / 2))).mono'
          ((hsm_l.mono (F.le m)).mul (Real.continuous_exp.comp_stronglyMeasurable ((hu_meas (m + 1) (by omega) hk2).neg.mono (F.le _)))).aestronglyMeasurable
          (by filter_upwards [hprev_bd_all, hprev_bd (m + 1) (by omega) hk2] with ω hp hω
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
                abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
              have hω2 : P[u (m + 1) | F m] ω ≤ 1 := by simpa only [Nat.add_sub_cancel] using hω.2
              have h1 := mul_le_mul hp (Real.exp_le_exp.mpr (by linarith : P[u (m + 1) | F m] ω / 2 ≤ 1 / 2)) (Real.exp_pos _).le (Real.exp_pos _).le
              have h2 := Real.exp_le_one_iff.mpr (by linarith [(hu_bd (m + 1) (by omega) hk2 ω).1] : -(u (m + 1) ω) ≤ 0)
              calc (prev ω * Real.exp (P[u (m + 1) | F m] ω / 2)) * Real.exp (-(u (m + 1) ω))
                  ≤ (Real.exp (((m - t0 + 1 : ℕ) : ℝ) / 2) * Real.exp (1 / 2)) * 1 :=
                      mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
                _ = _ := mul_one _)
      have hpull : P[fun ω => (prev ω * Real.exp (P[u (m + 1) | F m] ω / 2)) * Real.exp (-(u (m + 1) ω)) | F m] =ᵐ[P]
          fun ω => (prev ω * Real.exp (P[u (m + 1) | F m] ω / 2)) * P[fun ω' => Real.exp (-(u (m + 1) ω')) | F m] ω :=
        condExp_mul_of_stronglyMeasurable_left hsm_l hint_prod hint_e
      rw [show (fun ω => Real.exp ((1 / 2 : ℝ) * ∑ t ∈ Finset.Icc t0 (m + 1),
          (P[u t | F (t - 1)] ω - 2 * u t ω))) =
          fun ω => (prev ω * Real.exp (P[u (m + 1) | F m] ω / 2)) * Real.exp (-(u (m + 1) ω)) by
        ext ω; simp only [prev, Finset.sum_Icc_succ_top (by omega : t0 ≤ m + 1), Nat.add_sub_cancel, ← Real.exp_add]; congr 1; ring,
        ← integral_condExp (μ := P) (F.le m), integral_congr_ae hpull]
      calc ∫ ω, prev ω * Real.exp (P[u (m + 1) | F m] ω / 2) * P[fun ω' => Real.exp (-(u (m + 1) ω')) | F m] ω ∂P
          ≤ ∫ ω, prev ω ∂P := by
              apply integral_mono_ae (integrable_condExp.congr hpull) hint_prev
              filter_upwards [hce_le] with ω hω
              have hmid : Real.exp (P[u (m + 1) | F m] ω / 2) * P[fun ω' => Real.exp (-(u (m + 1) ω')) | F m] ω ≤ 1 := by
                calc _ ≤ Real.exp (P[u (m + 1) | F m] ω / 2) * (1 - P[u (m + 1) | F m] ω / 2) :=
                        mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
                  _ ≤ Real.exp (P[u (m + 1) | F m] ω / 2) * Real.exp (-(P[u (m + 1) | F m] ω / 2)) :=
                        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(P[u (m + 1) | F m] ω / 2))]) (Real.exp_pos _).le
                  _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              rw [mul_assoc]
              calc prev ω * (Real.exp (P[u (m + 1) | F m] ω / 2) * P[fun ω' => Real.exp (-(u (m + 1) ω')) | F m] ω)
                  ≤ prev ω * 1 := mul_le_mul_of_nonneg_left hmid (Real.exp_pos _).le
                _ = prev ω := mul_one _
        _ ≤ 1 := ih (by omega)
  by_cases hle : t0 ≤ T
  · have hmgf := hstep_int T hle le_rfl
    have hintT : Integrable (fun ω => Real.exp ((1 / 2 : ℝ) *
        ∑ t ∈ Finset.Icc t0 T, (P[u t | F (t - 1)] ω - 2 * u t ω))) P := by
      have hall : ∀ᵐ ω ∂P, ∀ t ∈ (Finset.Icc t0 T : Set ℕ), P[u t | F (t - 1)] ω ≤ 1 :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun t ht => by
          have htm := Finset.mem_Icc.mp ht
          filter_upwards [hprev_bd t htm.1 htm.2] with ω hω; exact hω.2
      have hsmT : StronglyMeasurable (fun ω => ∑ t ∈ Finset.Icc t0 T, (P[u t | F (t - 1)] ω - 2 * u t ω)) := by
        refine Finset.stronglyMeasurable_fun_sum (Finset.Icc t0 T) fun t ht => ?_
        have htm := Finset.mem_Icc.mp ht
        have hcm : StronglyMeasurable (fun ω => P[u t | F (t - 1)] ω) :=
          (stronglyMeasurable_condExp (μ := P) (m := F (t - 1)) (f := u t)).mono (F.le _)
        exact hcm.sub (((hu_meas t htm.1 htm.2).mono (F.le t)).const_mul 2)
      refine (integrable_const (Real.exp (((T - t0 + 1 : ℕ) : ℝ) / 2))).mono'
        (Real.continuous_exp.comp_stronglyMeasurable (hsmT.const_mul (1 / 2 : ℝ))).aestronglyMeasurable ?_
      filter_upwards [hall] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; apply Real.exp_le_exp.mpr
      have : ∑ t ∈ Finset.Icc t0 T, (P[u t | F (t - 1)] ω - 2 * u t ω) ≤ ((T - t0 + 1 : ℕ) : ℝ) := by
        calc _ ≤ ∑ _ ∈ Finset.Icc t0 T, (1 : ℝ) := Finset.sum_le_sum fun t ht => by
                linarith [hω t ht, (hu_bd t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 ω).1]
          _ = ((Finset.Icc t0 T).card : ℝ) := by simp
          _ = ((T - t0 + 1 : ℕ) : ℝ) := by rw [Nat.card_Icc]; congr 1; omega
      linarith
    have hsub : {ω | ∑ t ∈ Finset.Icc t0 T, (P[u t | F (t - 1)] ω - 2 * u t ω) ≥ 2 * a} ⊆
        {ω | Real.exp a ≤ Real.exp ((1 / 2 : ℝ) * ∑ t ∈ Finset.Icc t0 T, (P[u t | F (t - 1)] ω - 2 * u t ω))} :=
      fun ω hω => Real.exp_le_exp.mpr (by linarith [Set.mem_setOf_eq.mp hω])
    have hmk := le_trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos a).le)
      (mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hintT (Real.exp a))
    have hdiv := (le_div_iff₀' (Real.exp_pos a)).mpr (le_trans hmk hmgf)
    rwa [one_div, ← Real.exp_neg] at hdiv
  · rw [Finset.Icc_eq_empty (by omega)]; simp only [Finset.sum_empty]
    by_cases ha0 : a = 0
    · subst ha0; simp only [mul_zero, ge_iff_le, le_refl, Set.setOf_true, neg_zero, Real.exp_zero]; exact measureReal_le_one
    · rw [show {ω : Ω | (0 : ℝ) ≥ 2 * a} = ∅ by ext ω; simp; linarith [lt_of_le_of_ne ha (Ne.symm ha0)]]
      simp; positivity

private noncomputable def tsEllTilde (d : ℕ) (R δ : ℝ) (t : ℕ) : ℝ :=
  R * Real.sqrt ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (2 / δ)) + 1

private lemma tsEllTilde_le_tsV {d : ℕ} {R δ : ℝ} {t : ℕ}
    (hd : 1 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht5 : 5 ≤ t) (htR : Real.exp (1 / R ^ 2) ≤ (t : ℝ)) :
    tsEllTilde d R δ t ≤ tsV d R δ t := by
  unfold tsEllTilde tsV
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have htR' : (5 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht5
  have hlt : 0 < Real.log (t : ℝ) := Real.log_pos (by linarith)
  have hl2 : Real.log 2 ≤ Real.log (t : ℝ) := Real.log_le_log (by norm_num) (by linarith)
  have hld : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hlog_split : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [show (2 / δ : ℝ) = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hlog_tδ : Real.log ((t : ℝ) / δ) = Real.log (t : ℝ) + Real.log (1 / δ) := by
    rw [show ((t : ℝ) / δ) = (t : ℝ) * (1 / δ) by ring, Real.log_mul (by positivity) (by positivity)]
  have hsq1 : Real.sqrt ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (2 / δ)) ≤
      2 * Real.sqrt ((d : ℝ) * Real.log ((t : ℝ) / δ)) := by
    rw [show (2 : ℝ) * Real.sqrt ((d : ℝ) * Real.log ((t : ℝ) / δ)) =
      Real.sqrt (4 * ((d : ℝ) * Real.log ((t : ℝ) / δ))) by rw [Real.sqrt_mul (by norm_num)]; norm_num]
    apply Real.sqrt_le_sqrt; rw [hlog_split, hlog_tδ]; nlinarith
  have h1R : 1 ≤ R * Real.sqrt ((d : ℝ) * Real.log ((t : ℝ) / δ)) := by
    have hlog_ge : 1 / R ^ 2 ≤ Real.log (t : ℝ) := by
      have := Real.log_le_log (Real.exp_pos _) htR; rwa [Real.log_exp] at this
    have hsq_ge : 1 / R ≤ Real.sqrt ((d : ℝ) * Real.log ((t : ℝ) / δ)) := by
      rw [show (1 / R : ℝ) = Real.sqrt (1 / R ^ 2) by
        rw [one_div, one_div, Real.sqrt_inv, Real.sqrt_sq hR.le]]
      apply Real.sqrt_le_sqrt; rw [hlog_tδ]; nlinarith
    calc (1 : ℝ) = R * (1 / R) := by field_simp [hR.ne']
      _ ≤ R * Real.sqrt ((d : ℝ) * Real.log ((t : ℝ) / δ)) := mul_le_mul_of_nonneg_left hsq_ge hR.le
  have h9 : R * Real.sqrt (9 * (d : ℝ) * Real.log ((t : ℝ) / δ)) =
      3 * R * Real.sqrt ((d : ℝ) * Real.log ((t : ℝ) / δ)) := by
    rw [show (9 : ℝ) * (d : ℝ) * Real.log ((t : ℝ) / δ) =
      9 * ((d : ℝ) * Real.log ((t : ℝ) / δ)) by ring, Real.sqrt_mul (by norm_num)]; norm_num; ring
  rw [h9]; nlinarith

private noncomputable def pickMinUnsatArm {N : ℕ}
    (unsat : Fin N → Prop) (s : Fin N → ℝ) (fallback : Fin N) : Fin N := by
  classical
  exact Fin.foldl N (fun best i => if unsat i ∧ (¬ unsat best ∨ s i < s best) then i else best) fallback

private lemma pickMinUnsatArm_spec {N : ℕ}
    (unsat : Fin N → Prop) (s : Fin N → ℝ) (fallback : Fin N) (hfb : unsat fallback) :
    unsat (pickMinUnsatArm unsat s fallback) ∧
    ∀ i : Fin N, unsat i → s (pickMinUnsatArm unsat s fallback) ≤ s i := by
  classical
  have hinv : ∀ k : ℕ, (hk : k ≤ N) →
      let cur := Fin.foldl k (fun best (i : Fin k) =>
        if unsat ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ∧
           (¬ unsat best ∨ s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ < s best)
        then ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ else best) fallback
      unsat cur ∧ ∀ j : Fin N, j.val < k → unsat j → s cur ≤ s j := by
    intro k hk; induction k with
    | zero => exact ⟨hfb, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ m ih =>
      simp only [Fin.foldl_succ_last]
      set prev := Fin.foldl m (fun best (i : Fin m) =>
        if unsat ⟨i.val, by omega⟩ ∧ (¬ unsat best ∨ s ⟨i.val, by omega⟩ < s best)
        then ⟨i.val, by omega⟩ else best) fallback
      have hprev := ih (by omega)
      set last : Fin N := ⟨m, by omega⟩
      split_ifs with hc
      · refine ⟨hc.1, fun j hj huj => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hlt
        · rw [show j = last from Fin.ext heq]
          exact le_rfl
        · exact le_trans (hc.2.resolve_left (not_not.mpr hprev.1)).le (hprev.2 j hlt huj)
      · refine ⟨hprev.1, fun j hj huj => ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with heq | hlt
        · rw [show j = last from Fin.ext heq] at huj ⊢
          by_contra hgt; push_neg at hgt; exact hc ⟨huj, Or.inr hgt⟩
        · exact hprev.2 j hlt huj
  have h := hinv N le_rfl; exact ⟨h.1, fun i hui => h.2 i i.isLt hui⟩

private lemma pickMinUnsatArm_measurable {N : ℕ} {Ω : Type} {m : MeasurableSpace Ω}
    (unsat : Fin N → Ω → Prop) (s : Fin N → Ω → ℝ) (fallback : Ω → Fin N)
    (hu : ∀ i, MeasurableSet[m] {ω | unsat i ω})
    (hs : ∀ i, Measurable[m] (s i)) (hfb : Measurable[m] fallback) :
    Measurable[m] (fun ω => pickMinUnsatArm (fun i => unsat i ω) (fun i => s i ω) (fallback ω)) := by
  classical
  have hind : ∀ k : ℕ, (hk : k ≤ N) →
      Measurable[m] (fun ω => Fin.foldl k (fun best (i : Fin k) =>
        if unsat ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ω ∧
           (¬ unsat best ω ∨ s ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ω < s best ω)
        then ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ else best) (fallback ω)) := by
    intro k hk; induction k with
    | zero => exact hfb
    | succ r ih =>
      simp only [Fin.foldl_succ_last]
      set g : Ω → Fin N := fun ω => Fin.foldl r (fun best (i : Fin r) =>
        if unsat ⟨i.val, by omega⟩ ω ∧ (¬ unsat best ω ∨ s ⟨i.val, by omega⟩ ω < s best ω)
        then ⟨i.val, by omega⟩ else best) (fallback ω)
      have hg : Measurable[m] g := ih (by omega)
      set last : Fin N := ⟨r, by omega⟩
      have hnu : MeasurableSet[m] {ω | ¬ unsat (g ω) ω} := by
        rw [show {ω | ¬ unsat (g ω) ω} = ⋃ j : Fin N, ({ω | g ω = j} ∩ {ω | unsat j ω}ᶜ) by ext ω; simp]
        exact MeasurableSet.iUnion fun j => (hg (measurableSet_singleton j)).inter (hu j).compl
      have hsl : MeasurableSet[m] {ω | s last ω < s (g ω) ω} := by
        rw [show {ω | s last ω < s (g ω) ω} = ⋃ j : Fin N, ({ω | g ω = j} ∩ {ω | s last ω < s j ω}) by ext ω; simp]
        exact MeasurableSet.iUnion fun j => (hg (measurableSet_singleton j)).inter (measurableSet_lt (hs last) (hs j))
      exact Measurable.ite ((hu last).inter (hnu.union hsl)) measurable_const hg
  exact hind N le_rfl

private lemma min_one_mul_le {x c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c) :
    min 1 (c * x) ≤ c * min 1 x := by
  by_cases h1 : 1 ≤ x
  · rw [min_eq_left h1, mul_one]; exact le_trans (min_le_left _ _) hc
  · rw [min_eq_right (le_of_not_ge h1)]; exact min_le_right _ _

  -- Define random deviation Mfn and prove its exponential moment, tail, and mean bounds
private noncomputable def claim1Mfn (d N : ℕ) (hN : 1 ≤ N) (branchD : Bool) :
    (Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ := fun p z =>
    if branchD then Real.sqrt (dotProduct z z)
    else Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N =>
      if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
      else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i))

private lemma claim1_Mfn_core (d N : ℕ) (hN : 1 ≤ N) (branchD : Bool)
    (Brate kConst : ℝ) (hBrate_ge : (1 / 2 : ℝ) ≤ Brate)
    (hBrate_eq : Brate = if branchD then (d : ℝ) / 2 else Real.log (2 * (N : ℝ)))
    (hk_sq : kConst ^ 2 / 4 = 16 * Brate) (hk_pos : 0 < kConst) :
    let Mfn := claim1Mfn d N hN branchD
    (∀ p z, 0 ≤ Mfn p z) ∧
    Measurable (Function.uncurry Mfn) ∧
    (∀ p, ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) ≤ 1) := by
  intro Mfn
  have hMfn_nn : ∀ p z, 0 ≤ Mfn p z := by
    intro p z; unfold Mfn claim1Mfn; split_ifs
    · exact Real.sqrt_nonneg _
    · exact le_trans (by split_ifs <;> first | exact le_rfl | exact div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (Finset.le_sup' (fun i : Fin N =>
          if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
          else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i))
          (Finset.mem_univ ⟨0, hN⟩))
  have hMfn_meas : Measurable (Function.uncurry Mfn) := by
    unfold Function.uncurry Mfn claim1Mfn
    by_cases hbr : branchD = true
    · simp only [hbr, ite_true]
      exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun k _ =>
        ((measurable_pi_apply k).comp measurable_snd).mul ((measurable_pi_apply k).comp measurable_snd))
    · simp only [hbr, Bool.false_eq_true, ite_false]
      refine measurable_finset_sup'_real Finset.univ ⟨⟨0, hN⟩, Finset.mem_univ _⟩ _ fun i _ => ?_
      have hbi : ∀ k : Fin d, Measurable (fun q : ((Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) => q.1.1 i k) :=
        fun k => (measurable_pi_apply k).comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst))
      have hAj : ∀ r c : Fin d, Measurable (fun q : ((Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) => q.1.2 r c) :=
        fun r c => (measurable_pi_apply c).comp ((measurable_pi_apply r).comp (measurable_snd.comp measurable_fst))
      have hw : ∀ k : Fin d, Measurable (fun q : ((Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) =>
          (q.1.2ᵀ.mulVec (q.1.1 i)) k) :=
        fun k => Finset.measurable_sum Finset.univ fun r _ => (hAj r k).mul (hbi r)
      have hsn : Measurable (fun q : ((Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) =>
          symNorm (q.1.2 * q.1.2ᵀ) (q.1.1 i)) := by
        have hq : ∀ q : ((Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ),
            symNorm (q.1.2 * q.1.2ᵀ) (q.1.1 i) = Real.sqrt (∑ k : Fin d, ((q.1.2ᵀ.mulVec (q.1.1 i)) k) ^ 2) := fun q => by
          apply congr_arg Real.sqrt
          calc dotProduct (q.1.1 i) ((q.1.2 * q.1.2ᵀ).mulVec (q.1.1 i))
              = dotProduct (q.1.1 i) (q.1.2.mulVec (q.1.2ᵀ.mulVec (q.1.1 i))) := by rw [← Matrix.mulVec_mulVec]
            _ = dotProduct (q.1.2ᵀ.mulVec (q.1.1 i)) (q.1.2ᵀ.mulVec (q.1.1 i)) := by
                rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
            _ = ∑ k : Fin d, ((q.1.2ᵀ.mulVec (q.1.1 i)) k) ^ 2 := by simp [dotProduct, pow_two]
        simp_rw [hq]
        exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun k _ => (hw k).pow_const 2)
      have hnum : Measurable (fun q : ((Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ) × (Fin d → ℝ) =>
          |dotProduct (q.1.2ᵀ.mulVec (q.1.1 i)) q.2|) :=
        (Finset.measurable_sum Finset.univ fun k _ => (hw k).mul ((measurable_pi_apply k).comp measurable_snd)).abs
      exact Measurable.ite (hsn (measurableSet_singleton 0)) measurable_const (hnum.div hsn)
  have hMfn_mgf : ∀ (p : (Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ),
      ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) ≤ 1 := by
    intro p
    have hpull : ∫⁻ z, ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) =
        ENNReal.ofReal (Real.exp (-Brate)) *
        ∫⁻ z, ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4)) ∂(stdGaussVec d) := by
      rw [← lintegral_const_mul _ (by exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (((hMfn_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).div_const 4)))]
      congr 1; ext z; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
    rw [hpull]
    have hm_g : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * y ^ 2))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_id.pow_const 2)))
    have h1d_g : ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * y ^ 2)) ∂(gaussianReal 0 1) =
        ENNReal.ofReal (Real.sqrt 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal (gaussian_exp_sq_integrable (by norm_num))
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
        gaussian_exp_sq_integral (by norm_num)]
      congr 1; norm_num
    have hbound : ∫⁻ z, ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4)) ∂(stdGaussVec d) ≤
        ENNReal.ofReal (Real.exp Brate) := by
      unfold Mfn claim1Mfn; rw [hBrate_eq]; split_ifs
      · have hrew : (fun z : Fin d → ℝ => ENNReal.ofReal (Real.exp ((Real.sqrt (dotProduct z z)) ^ 2 / 4))) =
            fun z => ∏ k : Fin d, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * (z k) ^ 2)) := by
          ext z
          rw [Real.sq_sqrt (show 0 ≤ dotProduct z z from Finset.sum_nonneg fun _ _ => mul_self_nonneg _),
            show dotProduct z z / 4 = ∑ k : Fin d, (1 / 4 : ℝ) * (z k) ^ 2 by
              simp only [dotProduct, pow_two, div_eq_mul_inv, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro k _; ring,
            Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
        have hprod_eq : ∫⁻ z : Fin d → ℝ, ∏ k : Fin d, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * (z k) ^ 2))
            ∂(stdGaussVec d) = ENNReal.ofReal ((Real.sqrt 2) ^ d) := by
          unfold stdGaussVec
          rw [lintegral_pi_prod_eq_prod_lintegral (fun _ : Fin d => gaussianReal 0 1)
            (fun _ y => ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * y ^ 2))) (fun _ => hm_g)]
          simp_rw [h1d_g, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2)]
        rw [hrew, hprod_eq]
        apply ENNReal.ofReal_le_ofReal
        have hsq2_e : Real.sqrt 2 ≤ Real.exp (1 / 2 : ℝ) := by
          have h1 : (Real.sqrt 2) ^ 2 ≤ (Real.exp (1 / 2 : ℝ)) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul]; norm_num
            have := Real.exp_one_gt_d9; linarith
          nlinarith [Real.sqrt_nonneg 2, Real.exp_pos (1 / 2 : ℝ)]
        calc (Real.sqrt 2) ^ d ≤ (Real.exp (1 / 2 : ℝ)) ^ d :=
              pow_le_pow_left₀ (Real.sqrt_nonneg 2) hsq2_e d
          _ = Real.exp ((d : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      · have hpw : ∀ z : Fin d → ℝ,
            ENNReal.ofReal (Real.exp ((Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N =>
              if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
              else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i))) ^ 2 / 4)) ≤
            ∑ i : Fin N, ENNReal.ofReal (Real.exp ((if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
              else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) ^ 2 / 4)) := by
          intro z
          rcases Finset.exists_mem_eq_sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i : Fin N =>
            if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
            else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) with ⟨i0, hi0, heq⟩
          rw [heq]
          exact Finset.single_le_sum (f := fun i : Fin N =>
            ENNReal.ofReal (Real.exp ((if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
              else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) ^ 2 / 4)))
            (fun _ _ => zero_le) hi0
        have heach : ∀ i : Fin N,
            ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (Real.exp ((if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
              else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) ^ 2 / 4))
            ∂(stdGaussVec d) ≤ ENNReal.ofReal 2 := by
          intro i
          by_cases hs0 : symNorm (p.2 * p.2ᵀ) (p.1 i) = 0
          · simp [hs0]
          · simp only [hs0, ite_false]
            let w := p.2ᵀ.mulVec (p.1 i)
            have hwn : symNorm (p.2 * p.2ᵀ) (p.1 i) = Real.sqrt (dotProduct w w) := by
              apply congr_arg Real.sqrt
              calc dotProduct (p.1 i) ((p.2 * p.2ᵀ).mulVec (p.1 i))
                  = dotProduct (p.1 i) (p.2.mulVec (p.2ᵀ.mulVec (p.1 i))) := by rw [← Matrix.mulVec_mulVec]
                _ = dotProduct (Matrix.vecMul (p.1 i) p.2) (p.2ᵀ.mulVec (p.1 i)) := Matrix.dotProduct_mulVec _ _ _
                _ = dotProduct w w := by rw [(Matrix.mulVec_transpose p.2 (p.1 i)).symm]
            have hwp : 0 < dotProduct w w := Real.sqrt_pos.mp (by rw [← hwn]; exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0))
            let wu : Fin d → ℝ := (Real.sqrt (dotProduct w w))⁻¹ • w
            have hwu : dotProduct wu wu = 1 := by
              simp only [wu, smul_dotProduct, dotProduct_smul, smul_eq_mul]
              rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hwp.le]; exact inv_mul_cancel₀ hwp.ne'
            have hm_wu : Measurable (fun z : Fin d → ℝ => dotProduct wu z) :=
              Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k)
            have hrew : (fun z : Fin d → ℝ => ENNReal.ofReal (Real.exp ((|dotProduct w z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) ^ 2 / 4))) =
                fun z => ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * (dotProduct wu z) ^ 2)) := by
              ext z; rw [hwn, div_pow, sq_abs]; congr 3
              simp only [wu, smul_dotProduct, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hwp.le]; ring
            rw [hrew, ← lintegral_map hm_g hm_wu, stdGaussVec_map_dotProduct wu hwu, h1d_g]
            exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
        calc ∫⁻ z, _ ∂(stdGaussVec d)
            ≤ ∫⁻ z, ∑ i : Fin N, _ ∂(stdGaussVec d) := lintegral_mono hpw
          _ = ∑ i : Fin N, ∫⁻ z, ENNReal.ofReal (Real.exp ((if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
                else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) ^ 2 / 4))
                ∂(stdGaussVec d) := by
              have hmi : ∀ i : Fin N, Measurable (fun z : Fin d → ℝ =>
                  ENNReal.ofReal (Real.exp ((if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
                    else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) ^ 2 / 4))) := fun i => by
                by_cases hs0 : symNorm (p.2 * p.2ᵀ) (p.1 i) = 0
                · simp only [hs0, ite_true]; exact measurable_const
                · simp only [hs0, ite_false]
                  have hdp : Measurable (fun z : Fin d → ℝ => dotProduct (p.2ᵀ.mulVec (p.1 i)) z) :=
                    Finset.measurable_sum Finset.univ fun k _ => measurable_const.mul (measurable_pi_apply k)
                  exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                    (((hdp.abs.div_const _).pow_const 2).div_const 4))
              have hind : ∀ s : Finset (Fin N),
                  ∫⁻ z, ∑ i ∈ s, ENNReal.ofReal (Real.exp ((if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
                    else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) ^ 2 / 4))
                    ∂(stdGaussVec d) =
                  ∑ i ∈ s, ∫⁻ z, ENNReal.ofReal (Real.exp ((if symNorm (p.2 * p.2ᵀ) (p.1 i) = 0 then 0
                    else |dotProduct (p.2ᵀ.mulVec (p.1 i)) z| / symNorm (p.2 * p.2ᵀ) (p.1 i)) ^ 2 / 4))
                    ∂(stdGaussVec d) := fun s =>
                Finset.induction_on s (by simp) fun a s ha ih => by
                  simp_rw [Finset.sum_insert ha]
                  rw [lintegral_add_left (hmi a), ih]
              exact hind Finset.univ
          _ ≤ ∑ _ : Fin N, ENNReal.ofReal 2 := Finset.sum_le_sum fun i _ => heach i
          _ = ENNReal.ofReal (2 * (N : ℝ)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]; congr 1; ring
          _ = ENNReal.ofReal (Real.exp (Real.log (2 * (N : ℝ)))) := by rw [Real.exp_log (by positivity)]
    calc ENNReal.ofReal (Real.exp (-Brate)) * _
        ≤ ENNReal.ofReal (Real.exp (-Brate)) * ENNReal.ofReal (Real.exp Brate) := mul_le_mul_of_nonneg_left hbound bot_le
      _ = 1 := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
  exact ⟨hMfn_nn, hMfn_meas, hMfn_mgf⟩

private lemma claim1_Mfn_tail_mean (d N : ℕ)
    (Mfn : (Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ)
    (Brate kConst : ℝ) (hBrate_ge : (1 / 2 : ℝ) ≤ Brate)
    (hk_sq : kConst ^ 2 / 4 = 16 * Brate) (hk_pos : 0 < kConst)
    (hMfn_nn : ∀ p z, 0 ≤ Mfn p z)
    (hMfn_meas : Measurable (Function.uncurry Mfn))
    (hMfn_mgf : ∀ p, ∫⁻ z : Fin d → ℝ,
      ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) ≤ 1) :
    (∀ p, (stdGaussVec d).real {z | Mfn p z > kConst} ≤ 1 / 64) ∧
    (∀ p, Integrable (Mfn p) (stdGaussVec d)) ∧
    (∀ p, ∫ z, Mfn p z ∂(stdGaussVec d) ≤ kConst / 2) := by
  have hMfn_tail : ∀ p, (stdGaussVec d).real {z | Mfn p z > kConst} ≤ 1 / 64 := by
    intro p
    have hsub : {z | Mfn p z > kConst} ⊆ {z | ENNReal.ofReal (Real.exp (15 * Brate)) ≤
        ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate))} := by
      intro z hz; apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
      have hsq : kConst ^ 2 ≤ (Mfn p z) ^ 2 := pow_le_pow_left₀ hk_pos.le (le_of_lt hz) 2
      have hdiv : kConst ^ 2 / 4 ≤ (Mfn p z) ^ 2 / 4 := div_le_div_of_nonneg_right hsq (by norm_num)
      linarith [hk_sq, hdiv]
    have hmeas_p : Measurable (Mfn p) := hMfn_meas.comp (measurable_const.prodMk measurable_id)
    have hexp_m : Measurable (fun z => ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (((hmeas_p.pow_const 2).div_const 4).sub measurable_const))
    have hmk : ENNReal.ofReal (Real.exp (15 * Brate)) * (stdGaussVec d) {z | Mfn p z > kConst} ≤ 1 := by
      have hm1 := mul_meas_ge_le_lintegral₀ (μ := stdGaussVec d) hexp_m.aemeasurable
        (ENNReal.ofReal (Real.exp (15 * Brate)))
      exact le_trans (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le) (le_trans hm1 (hMfn_mgf p))
    have hprob : (stdGaussVec d) {z | Mfn p z > kConst} ≤ ENNReal.ofReal (Real.exp (-(15 * Brate))) := by
      calc _ = ENNReal.ofReal (Real.exp (-(15 * Brate))) *
              (ENNReal.ofReal (Real.exp (15 * Brate)) * (stdGaussVec d) {z | Mfn p z > kConst}) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
                Real.exp_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (Real.exp (-(15 * Brate))) * 1 := mul_le_mul_of_nonneg_left hmk bot_le
        _ = _ := mul_one _
    have hreal : (stdGaussVec d).real {z | Mfn p z > kConst} ≤ Real.exp (-(15 * Brate)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    have he15 : Real.exp (-(15 * Brate)) ≤ 1 / 64 := by
      rw [Real.exp_neg, one_div]; apply inv_anti₀ (by norm_num)
      have he1 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      exact le_of_lt (calc (64 : ℝ) = 2 ^ 6 := by norm_num
        _ < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
        _ = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (15 * Brate) := Real.exp_le_exp.mpr (by linarith))
    exact le_trans hreal he15
  have hMfn_int : ∀ p, Integrable (Mfn p) (stdGaussVec d) := by
    intro p
    refine ⟨(hMfn_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z => hMfn_nn p z)]
    have hpw : ∀ z, ENNReal.ofReal (Mfn p z) ≤
        ENNReal.ofReal (2 * Real.sqrt Brate * (2 * Real.exp ((Mfn p z) ^ 2 / 4 - Brate) + 1)) := by
      intro z; apply ENNReal.ofReal_le_ofReal
      set c := 2 * Real.sqrt Brate
      have hc_pos : 0 < c := by positivity
      have ham : Mfn p z / c ≤ ((Mfn p z / c) ^ 2 + 1) / 2 := by nlinarith [sq_nonneg (Mfn p z / c - 1)]
      have hsq : (Mfn p z / c) ^ 2 ≤ (Mfn p z) ^ 2 / (4 * Brate) := by
        rw [div_pow, show c ^ 2 = 4 * Brate by
          dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Brate)]; norm_num]
      have hex : (Mfn p z) ^ 2 / 4 - Brate ≤ Real.exp ((Mfn p z) ^ 2 / 4 - Brate) := by
        linarith [Real.add_one_le_exp ((Mfn p z) ^ 2 / 4 - Brate)]
      have hbr : (Mfn p z) ^ 2 / (4 * Brate) ≤ 1 + (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) / Brate := by
        have : (Mfn p z) ^ 2 / (4 * Brate) = 1 + ((Mfn p z) ^ 2 / 4 - Brate) / Brate := by
          field_simp [(by linarith : Brate ≠ 0)]; ring
        rw [this]; linarith [div_le_div_of_nonneg_right hex (by linarith : 0 ≤ Brate)]
      have hbr2 : (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) / Brate ≤ 2 * Real.exp ((Mfn p z) ^ 2 / 4 - Brate) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [Real.exp_pos ((Mfn p z) ^ 2 / 4 - Brate)]
      have hdiv : Mfn p z / c ≤ 2 * Real.exp ((Mfn p z) ^ 2 / 4 - Brate) + 1 := by
        linarith [Real.exp_pos ((Mfn p z) ^ 2 / 4 - Brate)]
      exact (div_le_iff₀' hc_pos).mp hdiv
    have hfin : ∫⁻ z, ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) < ⊤ :=
      lt_of_le_of_lt (hMfn_mgf p) ENNReal.one_lt_top
    calc ∫⁻ z, ENNReal.ofReal (Mfn p z) ∂(stdGaussVec d)
        ≤ ∫⁻ z, ENNReal.ofReal (2 * Real.sqrt Brate) *
            (ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) + 1) ∂(stdGaussVec d) := by
            apply lintegral_mono; intro z
            refine le_trans (hpw z) (le_of_eq ?_)
            rw [ENNReal.ofReal_mul (p := 2 * Real.sqrt Brate) (by positivity)]
            congr 1
            rw [ENNReal.ofReal_add (by positivity) zero_le_one,
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_one]
      _ = ENNReal.ofReal (2 * Real.sqrt Brate) *
            (ENNReal.ofReal 2 * ∫⁻ z, ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) + 1) := by
            have hme : Measurable (fun z => ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate))) :=
              ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                ((((hMfn_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).div_const 4).sub
                  measurable_const))
            have h2e : Measurable (fun z => ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) + 1) :=
              (measurable_const.mul hme).add measurable_const
            rw [lintegral_const_mul (ENNReal.ofReal (2 * Real.sqrt Brate)) h2e]
            congr 1
            rw [lintegral_add_right (fun z => ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)))
                measurable_const,
              lintegral_const_mul (ENNReal.ofReal 2) hme, lintegral_one, measure_univ]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin, ENNReal.one_lt_top⟩)
  have hMfn_mean : ∀ p, ∫ z, Mfn p z ∂(stdGaussVec d) ≤ kConst / 2 := by
    intro p
    have hpw : ∀ z, Mfn p z / (kConst / 2) ≤
        ((Mfn p z) ^ 2 / 4 - Brate + (Brate + 4 * Brate)) / (8 * Brate) := by
      intro z
      have h1 : Mfn p z / (kConst / 2) ≤ ((Mfn p z / (kConst / 2)) ^ 2 + 1) / 2 := by
        nlinarith [sq_nonneg (Mfn p z / (kConst / 2) - 1)]
      have h2 : (Mfn p z / (kConst / 2)) ^ 2 = (Mfn p z) ^ 2 / (16 * Brate) := by
        rw [div_pow, show (kConst / 2) ^ 2 = kConst ^ 2 / 4 by ring, hk_sq]
      rw [h2] at h1
      have : ((Mfn p z) ^ 2 / (16 * Brate) + 1) / 2 =
          ((Mfn p z) ^ 2 / 4 - Brate + (Brate + 4 * Brate)) / (8 * Brate) := by
        field_simp [(by linarith : Brate ≠ 0)]; ring
      linarith
    have hpw2 : ∀ z, Mfn p z / (kConst / 2) ≤
        (Real.exp ((Mfn p z) ^ 2 / 4 - Brate) + 5 * Brate) / (8 * Brate) := fun z =>
      le_trans (hpw z) (div_le_div_of_nonneg_right
        (by linarith [Real.add_one_le_exp ((Mfn p z) ^ 2 / 4 - Brate)]) (by positivity))
    have hexp_int : Integrable (fun z => Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) (stdGaussVec d) := by
      refine ⟨(Real.continuous_exp.measurable.comp ((((hMfn_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).div_const 4).sub measurable_const)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      exact lt_of_le_of_lt (hMfn_mgf p) ENNReal.one_lt_top
    have hexp_le1 : ∫ z, Real.exp ((Mfn p z) ^ 2 / 4 - Brate) ∂(stdGaussVec d) ≤ 1 := by
      have h1 := ofReal_integral_eq_lintegral_ofReal hexp_int (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      have h2 := hMfn_mgf p; rw [← h1] at h2
      have := ENNReal.toReal_mono ENNReal.one_ne_top h2
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le), ENNReal.toReal_one] at this
    have hint_le : ∫ z, Mfn p z / (kConst / 2) ∂(stdGaussVec d) ≤
        ∫ z, (Real.exp ((Mfn p z) ^ 2 / 4 - Brate) + 5 * Brate) / (8 * Brate) ∂(stdGaussVec d) :=
      integral_mono ((hMfn_int p).div_const _) ((hexp_int.add (integrable_const _)).div_const _) hpw2
    rw [integral_div, integral_div, integral_add hexp_int (integrable_const _), integral_const,
      probReal_univ, one_smul] at hint_le
    have hfrac_le1 : (1 + 5 * Brate) / (8 * Brate) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have : (∫ z, Mfn p z ∂(stdGaussVec d)) / (kConst / 2) ≤ 1 :=
      le_trans hint_le (le_trans (div_le_div_of_nonneg_right (by linarith) (by positivity)) hfrac_le1)
    exact (div_le_one (by positivity)).mp this
  exact ⟨hMfn_tail, hMfn_int, hMfn_mean⟩

private lemma claim1_hk_le_min {d N : ℕ} {branchD : Bool} {Brate kConst : ℝ}
    (hdR : (1 : ℝ) ≤ (d : ℝ)) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ))
    (hlog2N_ge : (1 : ℝ) < Real.log (2 * (N : ℝ)))
    (hbranchD_eq : branchD = decide ((d : ℝ) ≤ 4 * Real.log (2 * (N : ℝ))))
    (hBrate_eq : Brate = if branchD then (d : ℝ) / 2 else Real.log (2 * (N : ℝ)))
    (hkConst_eq : kConst = 8 * Real.sqrt Brate) :
    kConst ≤ 16 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) := by
  have hB_le_d : Brate ≤ (d : ℝ) := by
    rw [hBrate_eq]
    by_cases hbr : branchD = true
    · rw [hbr, if_pos rfl]; linarith
    · have hcmp : ¬ (d : ℝ) ≤ 4 * Real.log (2 * (N : ℝ)) := by
        intro hc; exact hbr (hbranchD_eq.trans (decide_eq_true hc))
      rw [if_neg hbr]; linarith [not_le.mp hcmp]
  have hB_le_4logN : Brate ≤ 4 * Real.log (N : ℝ) := by
    rw [hBrate_eq]
    by_cases hbr : branchD = true
    · have hcmp : (d : ℝ) ≤ 4 * Real.log (2 * (N : ℝ)) :=
        of_decide_eq_true (hbranchD_eq.symm.trans hbr)
      rw [hbr, if_pos rfl]; linarith
    · rw [if_neg hbr]; linarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]
  apply le_min
  · have h1 : Real.sqrt Brate ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hB_le_d
    rw [hkConst_eq]; linarith [Real.sqrt_nonneg (d : ℝ)]
  · have h2 : Real.sqrt Brate ≤ 2 * Real.sqrt (Real.log (N : ℝ)) := by
      calc Real.sqrt Brate ≤ Real.sqrt (4 * Real.log (N : ℝ)) := Real.sqrt_le_sqrt hB_le_4logN
        _ = Real.sqrt 4 * Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (Real.log (N : ℝ)) := by norm_num
    rw [hkConst_eq]; linarith

private lemma claim1_meas_helpers {d N T : ℕ} {R δ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) :
    (∀ t, 1 ≤ t → t ≤ T → Measurable[M.F t] (fun ω => M.b t (M.a t ω) ω)) ∧
    (∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (tsDesignMat M.b M.a t)) ∧
    (∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (fun ω => (tsDesignMat M.b M.a t ω)⁻¹)) ∧
    (∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (tsMuHat M.b M.r M.a t)) ∧
    (∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsS M t i)) ∧
    (∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsDelta M t i)) := by
  -- Measurability helpers for M.b, designMat, muHat, tsS, tsDelta, EmuT, Mt
  have hb_a_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F t] (fun ω => M.b t (M.a t ω) ω) := by
    intro t ht1 htT
    have hsum : (fun ω => M.b t (M.a t ω) ω) =
        fun ω => ∑ i : Fin N, if M.a t ω = i then M.b t i ω else 0 := by
      ext ω j; simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single (M.a t ω)]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]; refine Finset.measurable_sum _ fun i _ =>
      Measurable.ite (((M.ha_meas' t ht1 htT).mono (M.hFF' t ht1 htT).2 le_rfl) (measurableSet_singleton i))
        ((M.hb_meas t ht1 htT i).mono (M.F.mono (Nat.sub_le t 1)) le_rfl) measurable_const
  have hB_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (tsDesignMat M.b M.a t) := by
    intro t ht1 htT
    refine @measurable_pi_lambda Ω (Fin d) (fun _ => Fin d → ℝ) (M.F (t - 1)) _ _ fun i =>
      @measurable_pi_lambda Ω (Fin d) (fun _ => ℝ) (M.F (t - 1)) _ _ fun j => ?_
    simp only [tsDesignMat, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact measurable_const.add (Finset.measurable_sum (Finset.Ico 1 t) fun τ hτ => by
      have hτ1 : 1 ≤ τ := (Finset.mem_Ico.mp hτ).1
      have hτ2 : τ < t := (Finset.mem_Ico.mp hτ).2
      have hbm := (hb_a_meas τ hτ1 (le_trans hτ2.le htT)).mono (M.F.mono (Nat.le_sub_one_of_lt hτ2)) le_rfl
      exact ((measurable_pi_apply i).comp hbm).mul ((measurable_pi_apply j).comp hbm))
  have hBinv_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (fun ω => (tsDesignMat M.b M.a t ω)⁻¹) :=
    fun t ht1 htT => measurable_matrix_inv.comp (hB_meas t ht1 htT)
  have hmuHat_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (tsMuHat M.b M.r M.a t) := by
    intro t ht1 htT
    have hsum : Measurable[M.F (t - 1)] (fun ω => ∑ τ ∈ Finset.Ico 1 t, (M.r τ (M.a τ ω) ω) • M.b τ (M.a τ ω) ω) :=
      Finset.measurable_sum (Finset.Ico 1 t) fun τ hτ => by
        have hτ1 : 1 ≤ τ := (Finset.mem_Ico.mp hτ).1
        have hτ2 : τ < t := (Finset.mem_Ico.mp hτ).2
        exact ((M.hr_obs_meas τ hτ1 (le_trans hτ2.le htT)).mono (M.F.mono (Nat.le_sub_one_of_lt hτ2)) le_rfl).smul
          ((hb_a_meas τ hτ1 (le_trans hτ2.le htT)).mono (M.F.mono (Nat.le_sub_one_of_lt hτ2)) le_rfl)
    refine @measurable_pi_lambda Ω (Fin d) (fun _ => ℝ) (M.F (t - 1)) _ _ fun i => ?_
    simp only [tsMuHat, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hBinv_meas t ht1 htT))).mul
        ((measurable_pi_apply j).comp hsum)
  have hS_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsS M t i) := by
    intro t ht1 htT i; unfold tsS symNorm symQuadForm dotProduct Matrix.mulVec
    exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ fun r _ =>
      ((measurable_pi_apply r).comp (M.hb_meas t ht1 htT i)).mul
        (Finset.measurable_sum _ fun c _ =>
          ((measurable_pi_apply c).comp ((measurable_pi_apply r).comp (hBinv_meas t ht1 htT))).mul
            ((measurable_pi_apply c).comp (M.hb_meas t ht1 htT i))))
  have hΔ_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsDelta M t i) := by
    intro t ht1 htT i
    have hbaS : Measurable[M.F (t - 1)] (fun ω => M.b t (M.aStar t ω) ω) := by
      have hsum : (fun ω => M.b t (M.aStar t ω) ω) =
          fun ω => ∑ j : Fin N, if M.aStar t ω = j then M.b t j ω else 0 := by
        ext ω k; simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single (M.aStar t ω)]
        · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum]; refine Finset.measurable_sum _ fun j _ =>
        Measurable.ite ((M.haStar_meas t ht1 htT) (measurableSet_singleton j)) (M.hb_meas t ht1 htT j) measurable_const
    unfold tsDelta dotProduct
    exact (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp hbaS).mul measurable_const).sub
      (Finset.measurable_sum _ fun j _ => ((measurable_pi_apply j).comp (M.hb_meas t ht1 htT i)).mul measurable_const)
  exact ⟨hb_a_meas, hB_meas, hBinv_meas, hmuHat_meas, hS_meas, hΔ_meas⟩

private lemma lintegral_indep_step_le_one {Ω α β : Type}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure β) [IsProbabilityMeasure ν]
    (mBox : {m' : MeasurableSpace Ω // m' ≤ mΩ})
    {prev : Ω → ℝ≥0∞} {q : Ω → α} {ζ : Ω → β} {stepG : α → β → ℝ≥0∞}
    (hprev : Measurable[mBox.1] prev) (hq : Measurable[mBox.1] q)
    (hζ_m : Measurable ζ) (hζ_law : P.map ζ = ν)
    (hind : Indep (MeasurableSpace.comap ζ inferInstance) mBox.1 P)
    (hstep_m : Measurable (Function.uncurry stepG))
    (hstep_le1 : ∀ p, ∫⁻ z, stepG p z ∂ν ≤ 1) :
    ∫⁻ ω, prev ω * stepG (q ω) (ζ ω) ∂P ≤ ∫⁻ ω, prev ω ∂P := by
  let pairX : Ω → ℝ≥0∞ × α := fun ω => (prev ω, q ω)
  have hpair_m : Measurable[mBox.1] pairX := hprev.prodMk hq
  have hpair_amb : Measurable pairX := hpair_m.mono mBox.2 le_rfl
  have hindF : IndepFun pairX ζ P :=
    (indep_of_indep_of_le_right hind fun s hs => by
      rcases hs with ⟨u, hu, rfl⟩; exact hpair_m hu).symm
  have hprod_map : P.map (fun ω => (pairX ω, ζ ω)) = (P.map pairX).prod ν := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hpair_amb.aemeasurable hζ_m.aemeasurable).mp hindF,
      hζ_law]
  have hf_fst : Measurable (fun r : (ℝ≥0∞ × α) × β => r.1.1) :=
    measurable_fst.comp measurable_fst
  have hf_arg : Measurable (fun r : (ℝ≥0∞ × α) × β => (r.1.2, r.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hf_m : Measurable (fun r : (ℝ≥0∞ × α) × β => r.1.1 * stepG r.1.2 r.2) :=
    hf_fst.mul (hstep_m.comp hf_arg)
  calc ∫⁻ ω, prev ω * stepG (q ω) (ζ ω) ∂P
      = ∫⁻ r, r.1.1 * stepG r.1.2 r.2 ∂(P.map (fun ω => (pairX ω, ζ ω))) :=
          (lintegral_map hf_m (hpair_amb.prodMk hζ_m)).symm
    _ = ∫⁻ pr, (∫⁻ z, pr.1 * stepG pr.2 z ∂ν) ∂(P.map pairX) := by
          rw [hprod_map, lintegral_prod _ hf_m.aemeasurable]
    _ ≤ ∫⁻ pr, pr.1 ∂(P.map pairX) := lintegral_mono fun pr => by
          have hs_p : Measurable (stepG pr.2) :=
            hstep_m.comp ((measurable_const : Measurable fun _ : β => pr.2).prodMk measurable_id)
          rw [lintegral_const_mul pr.1 hs_p]
          calc pr.1 * ∫⁻ z, stepG pr.2 z ∂ν ≤ pr.1 * 1 :=
                mul_le_mul_of_nonneg_left (hstep_le1 pr.2) bot_le
            _ = pr.1 := mul_one _
    _ = ∫⁻ ω, prev ω ∂P := lintegral_map measurable_fst hpair_amb

private lemma claim1_G4_bound {d N T t0 : ℕ} {R δ Brate : ℝ}
    {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (hδ0 : 0 < δ) (ht0_ge1 : 1 ≤ t0) (ht0_le_T : t0 ≤ T)
    (hBrate_nn : 0 ≤ Brate)
    (Mfn : α → (Fin d → ℝ) → ℝ)
    (hMfn_meas : Measurable (Function.uncurry Mfn))
    (hMfn_mgf : ∀ p, ∫⁻ z : Fin d → ℝ,
      ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) ≤ 1)
    (Xmat : ℕ → Ω → α)
    (hXmat_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (Xmat t))
    (Mt : ℕ → Ω → ℝ) (hMt_eq : ∀ t ω, Mt t ω = Mfn (Xmat t ω) (M.ζ t ω))
    (hMt_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F t] (Mt t)) :
    P.real {ω | ∑ t ∈ Finset.Icc t0 T, (Mt t ω) ^ 2 ≥ 4 * (T : ℝ) * Brate + 4 * Real.log (8 / δ)} ≤ δ / 8 := by
  -- Good event G4: ∑_{t=t0}^T (Mt t)^2 ≤ 4 T Brate + 4 ln(8/δ)
  have hM2_mgf : ∀ k, t0 - 1 ≤ k → k ≤ T →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Icc t0 k, ((Mt t ω) ^ 2 / 4 - Brate))) ∂P ≤ 1 := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base =>
      rw [Finset.Icc_eq_empty (by omega)]; simp
    | succ m hm ih =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hrew : (fun ω => ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Icc t0 (m + 1), ((Mt t ω) ^ 2 / 4 - Brate)))) =
          fun ω => ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Icc t0 m, ((Mt t ω) ^ 2 / 4 - Brate))) *
            ENNReal.ofReal (Real.exp ((Mt (m + 1) ω) ^ 2 / 4 - Brate)) := by
        ext ω; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        apply congr_arg ENNReal.ofReal; apply congr_arg Real.exp
        exact Finset.sum_Icc_succ_top (by omega : t0 ≤ m + 1) (fun t => (Mt t ω) ^ 2 / 4 - Brate)
      let prev : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Icc t0 m, ((Mt t ω) ^ 2 / 4 - Brate)))
      have hprev_m : Measurable[M.F m] prev :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (Finset.measurable_sum (Finset.Icc t0 m) fun t ht =>
            let htm := Finset.mem_Icc.mp ht
            ((((hMt_meas t (by omega) (by omega)).mono (M.F.mono htm.2) le_rfl).pow_const 2).div_const 4).sub measurable_const))
      let stepG : α → (Fin d → ℝ) → ℝ≥0∞ :=
        fun p z => ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate))
      have hstepG_m : Measurable (Function.uncurry stepG) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (((hMfn_meas.pow_const 2).div_const 4).sub measurable_const))
      have hres := lintegral_indep_step_le_one P (stdGaussVec d) ⟨M.F m, M.F.le m⟩
        hprev_m (by simpa using hXmat_meas (m + 1) hm1 hk2)
        ((M.hζ_meas (m + 1) hm1 hk2).mono (M.F.le _) le_rfl)
        (M.hζ_law (m + 1) hm1 hk2)
        (by simpa using M.hζ_indep (m + 1) hm1 hk2)
        hstepG_m hMfn_mgf
      rw [hrew]
      simp_rw [hMt_eq (m + 1)]
      exact le_trans hres (ih (by omega))
  let G4 : Set Ω := {ω | ∑ t ∈ Finset.Icc t0 T, (Mt t ω) ^ 2 ≥ 4 * (T : ℝ) * Brate + 4 * Real.log (8 / δ)}
  have hG4_prob : P.real G4 ≤ δ / 8 := by
    have hsub : G4 ⊆ {ω | ENNReal.ofReal (Real.exp (Real.log (8 / δ))) ≤
        ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Icc t0 T, ((Mt t ω) ^ 2 / 4 - Brate)))} := by
      intro ω hω; apply ENNReal.ofReal_le_ofReal; apply Real.exp_le_exp.mpr
      simp only [G4, Set.mem_setOf_eq, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
        Nat.card_Icc, nsmul_eq_mul] at hω ⊢
      have hcard : ((T + 1 - t0 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : T + 1 - t0 ≤ T)
      nlinarith [mul_le_mul_of_nonneg_right hcard hBrate_nn]
    have hsum_m : Measurable (fun ω : Ω =>
        ENNReal.ofReal (Real.exp (∑ t ∈ Finset.Icc t0 T, ((Mt t ω) ^ 2 / 4 - Brate)))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (Finset.measurable_sum (Finset.Icc t0 T) fun t ht =>
          let htm := Finset.mem_Icc.mp ht
          ((((hMt_meas t (by omega) htm.2).mono (M.F.le t) le_rfl).pow_const 2).div_const 4).sub measurable_const))
    have hmk : ENNReal.ofReal (8 / δ) * P G4 ≤ 1 := by
      rw [← Real.exp_log (by positivity : 0 < 8 / δ)]
      have hm1 := mul_meas_ge_le_lintegral₀ (μ := P) hsum_m.aemeasurable (ENNReal.ofReal (Real.exp (Real.log (8 / δ))))
      exact le_trans (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le) (le_trans hm1 (hM2_mgf T (by omega) le_rfl))
    have hP : P G4 ≤ ENNReal.ofReal (δ / 8) := by
      calc P G4 = ENNReal.ofReal (δ / 8) * (ENNReal.ofReal (8 / δ) * P G4) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                show (δ / 8) * (8 / δ) = 1 by field_simp [hδ0.ne'], ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (δ / 8) * 1 := mul_le_mul_of_nonneg_left hmk bot_le
        _ = ENNReal.ofReal (δ / 8) := mul_one _
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  exact hG4_prob

open scoped Classical in
private lemma claim1_step_bound {d N T t0 : ℕ} {R δ kConst : ℝ}
    {Ω α : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P)
    (hd : 1 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht0_ge5 : 5 ≤ t0) (ht0_geR : Real.exp (1 / R ^ 2) ≤ (t0 : ℝ))
    (hv : (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) ∨ (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ T))
    (hk_pos : 0 < kConst)
    (Mfn : α → (Fin d → ℝ) → ℝ)
    (hMfn_nn : ∀ p z, 0 ≤ Mfn p z)
    (hMfn_meas : Measurable (Function.uncurry Mfn))
    (hMfn_tail : ∀ p, (stdGaussVec d).real {z | Mfn p z > kConst} ≤ 1 / 64)
    (hMfn_int : ∀ p, Integrable (Mfn p) (stdGaussVec d))
    (hMfn_mean : ∀ p, ∫ z, Mfn p z ∂(stdGaussVec d) ≤ kConst / 2)
    (hS_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsS M t i))
    (hΔ_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsDelta M t i))
    (hmuHat_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (tsMuHat M.b M.r M.a t))
    (Xmat : ℕ → Ω → α)
    (hXmat_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (Xmat t))
    (Mt : ℕ → Ω → ℝ) (hMt_eq : ∀ t ω, Mt t ω = Mfn (Xmat t ω) (M.ζ t ω))
    (hMt_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F t] (Mt t))
    (hMt_dev : ∀ t, 1 ≤ t → t ≤ T → ∀ ω (i : Fin N),
      |tsTheta M t i ω - dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω)| ≤
        M.v t * Mt t ω * tsS M t i ω)
    (EmuT : ℕ → Ω → Prop)
    (hEmuT_eq : ∀ t ω, EmuT t ω = ∀ i : Fin N,
      |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| ≤
        tsEllTilde d R δ t * tsS M t i ω)
    (hEmuT_meas : ∀ t, 1 ≤ t → t ≤ T → MeasurableSet[M.F (t - 1)] {ω | EmuT t ω})
    (g0 : ℕ → ℝ) (hg0_eq : ∀ t, g0 t = kConst * M.v t + tsEllTilde d R δ t)
    (regP : ℕ → Ω → ℝ) (hregP_eq : ∀ t ω, regP t ω = if EmuT t ω then tsRegret M t ω else 0)
    (uVar : ℕ → Ω → ℝ) (huVar_eq : ∀ t ω, uVar t ω = min 1 (g0 t * tsS M t (M.a t ω) ω))
    (wVar : ℕ → Ω → ℝ) (hwVar_eq : ∀ t ω, wVar t ω =
      min 1 ((kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω))
    (hS_bd : ∀ t, 1 ≤ t → t ≤ T → ∀ i ω, 0 ≤ tsS M t i ω ∧ tsS M t i ω ≤ 1)
    (hv_nn : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ M.v t)
    (hg0_ge1 : ∀ t, 1 ≤ t → t ≤ T → 1 ≤ g0 t)
    (hw_bd : ∀ t, t0 ≤ t → t ≤ T → ∀ ω, 0 ≤ wVar t ω ∧ wVar t ω ≤ 1)
    (hu_le_w : ∀ t, t0 ≤ t → t ≤ T → ∀ ω, uVar t ω ≤ wVar t ω)
    (hw_meas : ∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (wVar t))
    (hu_meas : ∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (uVar t))
    (hregP_meas : ∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (regP t))
    (hregP_bd : ∀ t, t0 ≤ t → t ≤ T → ∀ ω, 0 ≤ regP t ω ∧ regP t ω ≤ 1)
    (t : ℕ) (ht1 : t0 ≤ t) (ht2 : t ≤ T) :
    P[regP t | M.F (t - 1)] ≤ᵐ[P] fun ω => 76 * P[wVar t | M.F (t - 1)] ω := by
  have ht1' : 1 ≤ t := by omega
  haveI : SigmaFinite (P.trim (M.F.le (t - 1))) := (isFiniteMeasure_trim (M.F.le (t - 1))).toSigmaFinite
  have hv_ge : tsV d R δ t ≤ M.v t := by
    rcases hv with h | h
    · rw [h t ht1' ht2]
    · rw [h t ht1' ht2]; unfold tsV
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast ht2) hδ0.le))
        (by positivity))) hR.le
  have hell_le_v : tsEllTilde d R δ t ≤ M.v t :=
    le_trans (tsEllTilde_le_tsV hd hR hδ0 hδ1 (le_trans ht0_ge5 ht1) (le_trans ht0_geR (by exact_mod_cast ht1))) hv_ge
  have hi_wVar : Integrable (wVar t) P :=
    (integrable_const (1 : ℝ)).mono' ((hw_meas t ht1 ht2).mono (M.F.le t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hw_bd t ht1 ht2 ω).1]; exact (hw_bd t ht1 ht2 ω).2)
  have hi_uVar : Integrable (uVar t) P :=
    (integrable_const (1 : ℝ)).mono' ((hu_meas t ht1 ht2).mono (M.F.le t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by
        rw [huVar_eq t ω, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (mul_nonneg (le_trans zero_le_one (hg0_ge1 t ht1' ht2)) (hS_bd t ht1' ht2 _ ω).1))]
        exact min_le_left _ _)
  have hi_regP : Integrable (regP t) P :=
    (integrable_const (1 : ℝ)).mono' ((hregP_meas t ht1 ht2).mono (M.F.le t)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hregP_bd t ht1 ht2 ω).1]; exact (hregP_bd t ht1 ht2 ω).2)
  -- Step A: Conditional probability of M_t > kConst is ≤ 1/64, and conditional mean of M_t is ≤ kConst/2
  let badM : Set Ω := {ω | Mt t ω > kConst}
  have hbadM_meas : MeasurableSet badM :=
    measurableSet_lt measurable_const ((hMt_meas t ht1' ht2).mono (M.F.le t) le_rfl)
  have hi_badM : Integrable (Set.indicator badM (1 : Ω → ℝ)) P := (integrable_const 1).indicator hbadM_meas
  have hbadM_cond : P[Set.indicator badM (1 : Ω → ℝ) | M.F (t - 1)] ≤ᵐ[P] fun _ => (1 / 64 : ℝ) := by
    let fB : α → (Fin d → ℝ) → ℝ := fun p z => if Mfn p z > kConst then 1 else 0
    have hfB_m : Measurable (Function.uncurry fB) := Measurable.ite (measurableSet_lt measurable_const hMfn_meas) measurable_const measurable_const
    have hrew : Set.indicator badM (1 : Ω → ℝ) = fun ω => fB (Xmat t ω) (M.ζ t ω) := by
      ext ω
      simp only [Set.indicator_apply, Set.mem_setOf_eq, badM, fB, hMt_eq, Pi.one_apply, gt_iff_lt]
    rw [hrew]
    filter_upwards [condExp_indep_eval P ⟨M.F (t - 1), M.F.le (t - 1)⟩ (hXmat_meas t ht1' ht2)
      ((M.hζ_meas t ht1' ht2).mono (M.F.le t) le_rfl) (M.hζ_indep t ht1' ht2) hfB_m
      (by rw [← hrew]; exact hi_badM)] with ω hω
    rw [hω, M.hζ_law t ht1' ht2]
    have hmz : MeasurableSet {z | Mfn (Xmat t ω) z > kConst} :=
      measurableSet_lt measurable_const (hMfn_meas.comp (measurable_const.prodMk measurable_id))
    have : ∫ z, fB (Xmat t ω) z ∂(stdGaussVec d) = (stdGaussVec d).real {z | Mfn (Xmat t ω) z > kConst} := by
      rw [show (fun z => fB (Xmat t ω) z) = Set.indicator {z | Mfn (Xmat t ω) z > kConst} (1 : (Fin d → ℝ) → ℝ) by
        ext z; simp only [Set.indicator_apply, Set.mem_setOf_eq, fB, Pi.one_apply, gt_iff_lt],
        integral_indicator_one hmz]
    rw [this]; exact hMfn_tail (Xmat t ω)
  have hMt_int : Integrable (Mt t) P := by
    have hindF : IndepFun (Xmat t) (M.ζ t) P :=
      (indep_of_indep_of_le_right (M.hζ_indep t ht1' ht2) (fun s hs => by
        rcases hs with ⟨u, hu, rfl⟩; exact hXmat_meas t ht1' ht2 hu)).symm
    have hpm := (indepFun_iff_map_prod_eq_prod_map_map
      ((hXmat_meas t ht1' ht2).mono (M.F.le _) le_rfl).aemeasurable
      ((M.hζ_meas t ht1' ht2).mono (M.F.le t) le_rfl).aemeasurable).mp hindF
    have hfin_int : ∫⁻ ω, ENNReal.ofReal (Mt t ω) ∂P < ⊤ := by
      have hm_e : Measurable (fun r : α × (Fin d → ℝ) => ENNReal.ofReal (Mfn r.1 r.2)) :=
        ENNReal.measurable_ofReal.comp hMfn_meas
      have hpair_m : Measurable (fun ω : Ω => (Xmat t ω, M.ζ t ω)) :=
        ((hXmat_meas t ht1' ht2).mono (M.F.le _) le_rfl).prodMk ((M.hζ_meas t ht1' ht2).mono (M.F.le t) le_rfl)
      calc ∫⁻ ω, ENNReal.ofReal (Mt t ω) ∂P
          = ∫⁻ ω, ENNReal.ofReal (Mfn (Xmat t ω) (M.ζ t ω)) ∂P := lintegral_congr fun ω => by rw [hMt_eq]
        _ = ∫⁻ r, ENNReal.ofReal (Mfn r.1 r.2) ∂(P.map (fun ω => (Xmat t ω, M.ζ t ω))) :=
              (lintegral_map hm_e hpair_m).symm
        _ = ∫⁻ p, (∫⁻ z, ENNReal.ofReal (Mfn p z) ∂(stdGaussVec d)) ∂(P.map (Xmat t)) := by
              rw [hpm, M.hζ_law t ht1' ht2, lintegral_prod _ hm_e.aemeasurable]
        _ ≤ ∫⁻ _, ENNReal.ofReal (kConst / 2) ∂(P.map (Xmat t)) := lintegral_mono fun p => by
              rw [← ofReal_integral_eq_lintegral_ofReal (hMfn_int p) (Filter.Eventually.of_forall fun z => hMfn_nn p z)]
              exact ENNReal.ofReal_le_ofReal (hMfn_mean p)
        _ = ENNReal.ofReal (kConst / 2) := by
              rw [lintegral_const, Measure.map_apply ((hXmat_meas t ht1' ht2).mono (M.F.le _) le_rfl) MeasurableSet.univ,
                Set.preimage_univ, measure_univ, mul_one]
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact ⟨((hMt_meas t ht1' ht2).mono (M.F.le t) le_rfl).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => by rw [hMt_eq]; exact hMfn_nn _ _)).mpr hfin_int⟩
  have hMt_cond : P[Mt t | M.F (t - 1)] ≤ᵐ[P] fun _ => kConst / 2 := by
    have hMt_eq' : Mt t = fun ω => Mfn (Xmat t ω) (M.ζ t ω) := funext (hMt_eq t)
    have hMt_int' : Integrable (fun ω => Mfn (Xmat t ω) (M.ζ t ω)) P := hMt_eq' ▸ hMt_int
    rw [hMt_eq']
    filter_upwards [condExp_indep_eval P ⟨M.F (t - 1), M.F.le (t - 1)⟩ (hXmat_meas t ht1' ht2)
      ((M.hζ_meas t ht1' ht2).mono (M.F.le t) le_rfl) (M.hζ_indep t ht1' ht2) hMfn_meas hMt_int'] with ω hω
    rw [hω, M.hζ_law t ht1' ht2]; exact hMfn_mean (Xmat t ω)
  -- Step B: On EmuT t, P(a(t) unsaturated | F(t-1)) ≥ 1/30
  let satSet : Ω → Fin N → Prop := fun ω i => tsDelta M t i ω > g0 t * tsS M t i ω
  let unsatEv : Set Ω := {ω | ¬ satSet ω (M.a t ω)}
  have hm_unsat : MeasurableSet unsatEv := by
    rw [show unsatEv = ⋃ i : Fin N, ({ω | M.a t ω = i} ∩ {ω | ¬ satSet ω i}) by ext ω; simp [unsatEv]]
    exact MeasurableSet.iUnion fun i =>
      (((M.ha_meas' t ht1' ht2).mono (M.F'.le _) le_rfl) (measurableSet_singleton i)).inter
        (measurableSet_lt ((measurable_const.mul (hS_meas t ht1' ht2 i)).mono (M.F.le _) le_rfl)
          ((hΔ_meas t ht1' ht2 i).mono (M.F.le _) le_rfl)).compl
  have hi_unsat : Integrable (Set.indicator unsatEv (1 : Ω → ℝ)) P := (integrable_const 1).indicator hm_unsat
  have hunsat_cond : ∀ᵐ ω ∂P, EmuT t ω → P[Set.indicator unsatEv (1 : Ω → ℝ) | M.F (t - 1)] ω ≥ 1 / 30 := by
    let optEv : Set Ω := {ω | tsTheta M t (M.aStar t ω) ω > dotProduct (M.b t (M.aStar t ω) ω) M.μ}
    have hm_opt : MeasurableSet optEv := by
      rw [show optEv = ⋃ i : Fin N, ({ω | M.aStar t ω = i} ∩ {ω | tsTheta M t i ω > dotProduct (M.b t i ω) M.μ}) by ext ω; simp [optEv]]
      refine MeasurableSet.iUnion fun i => (((M.haStar_meas t ht1' ht2).mono (M.F.le _) le_rfl) (measurableSet_singleton i)).inter ?_
      have hth : Measurable (tsTheta M t i) := by
        unfold tsTheta tsMuTilde dotProduct Matrix.mulVec
        exact Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun j _ =>
          ((measurable_pi_apply j).comp ((M.hb_meas t ht1' ht2 i).mono (M.F.le _) le_rfl)).mul
            (((measurable_pi_apply j).comp ((hmuHat_meas t ht1' ht2).mono (M.F.le _) le_rfl)).add
              (measurable_const.mul (Finset.measurable_sum (Finset.univ : Finset (Fin d)) fun k _ =>
                ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp ((M.hinvSqrt_meas t ht1' ht2).mono (M.F.le _) le_rfl))).mul
                  ((measurable_pi_apply k).comp ((M.hζ_meas t ht1' ht2).mono (M.F.le t) le_rfl)))))
      exact measurableSet_lt (Finset.measurable_sum _ fun j _ =>
        ((measurable_pi_apply j).comp ((M.hb_meas t ht1' ht2 i).mono (M.F.le _) le_rfl)).mul measurable_const) hth
    have hi_opt : Integrable (Set.indicator optEv (1 : Ω → ℝ)) P := (integrable_const 1).indicator hm_opt
    let X2 : Ω → (Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × Fin N :=
      fun ω => (fun i => M.b t i ω, M.invSqrt t ω, tsMuHat M.b M.r M.a t ω, M.aStar t ω)
    have hX2_m : Measurable[M.F (t - 1)] X2 :=
      (@measurable_pi_lambda Ω (Fin N) (fun _ => Fin d → ℝ) (M.F (t - 1)) _ _ fun i => M.hb_meas t ht1' ht2 i).prodMk
        ((M.hinvSqrt_meas t ht1' ht2).prodMk ((hmuHat_meas t ht1' ht2).prodMk (M.haStar_meas t ht1' ht2)))
    let T2 := (Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) × Fin N
    let gOpt : T2 → (Fin d → ℝ) → Prop := fun p z =>
      dotProduct (p.1 p.2.2.2) (p.2.2.1 + M.v t • p.2.1.mulVec z) > dotProduct (p.1 p.2.2.2) M.μ
    let fOpt : T2 → (Fin d → ℝ) → ℝ := fun p z => if gOpt p z then 1 else 0
    have hfOpt_m : Measurable (Function.uncurry fOpt) := Measurable.ite
      (by rw [show {q : T2 × (Fin d → ℝ) | gOpt q.1 q.2} = ⋃ j : Fin N,
            ({q : T2 × (Fin d → ℝ) | q.1.2.2.2 = j} ∩
             {q : T2 × (Fin d → ℝ) | dotProduct (q.1.1 j) (q.1.2.2.1 + M.v t • q.1.2.1.mulVec q.2) > dotProduct (q.1.1 j) M.μ}) by ext q; simp [gOpt]]
          refine MeasurableSet.iUnion fun j => ?_
          have hm_idx : Measurable (fun q : T2 × (Fin d → ℝ) => q.1.2.2.2) :=
            measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
          have hm_bj : ∀ r : Fin d, Measurable (fun q : T2 × (Fin d → ℝ) => q.1.1 j r) :=
            fun r => (measurable_pi_apply r).comp ((measurable_pi_apply j).comp (measurable_fst.comp measurable_fst))
          have hm_mu : ∀ r : Fin d, Measurable (fun q : T2 × (Fin d → ℝ) => q.1.2.2.1 r) :=
            fun r => (measurable_pi_apply r).comp (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))
          have hm_S : ∀ r c : Fin d, Measurable (fun q : T2 × (Fin d → ℝ) => q.1.2.1 r c) :=
            fun r c => (measurable_pi_apply c).comp ((measurable_pi_apply r).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))
          have hm_lhs : Measurable (fun q : T2 × (Fin d → ℝ) => dotProduct (q.1.1 j) M.μ) :=
            Finset.measurable_sum Finset.univ fun r _ => (hm_bj r).mul measurable_const
          have hm_rhs : Measurable (fun q : T2 × (Fin d → ℝ) => dotProduct (q.1.1 j) (q.1.2.2.1 + M.v t • q.1.2.1.mulVec q.2)) :=
            Finset.measurable_sum Finset.univ fun r _ =>
              (hm_bj r).mul ((hm_mu r).add (measurable_const.mul
                (Finset.measurable_sum Finset.univ fun c _ => (hm_S r c).mul ((measurable_pi_apply c).comp measurable_snd))))
          exact (hm_idx (measurableSet_singleton j)).inter (measurableSet_lt hm_lhs hm_rhs))
      measurable_const measurable_const
    have hopt_cond : ∀ᵐ ω ∂P, EmuT t ω → tsS M t (M.aStar t ω) ω > 0 →
        P[Set.indicator optEv (1 : Ω → ℝ) | M.F (t - 1)] ω ≥ tsProbP := by
      have hrew : Set.indicator optEv (1 : Ω → ℝ) = fun ω => fOpt (X2 ω) (M.ζ t ω) := by
        ext ω; simp only [Set.indicator_apply, optEv, Set.mem_setOf_eq, fOpt, gOpt, X2, tsTheta, tsMuTilde, Pi.one_apply, gt_iff_lt]
      rw [hrew]
      filter_upwards [condExp_indep_eval P ⟨M.F (t - 1), M.F.le (t - 1)⟩ hX2_m
        ((M.hζ_meas t ht1' ht2).mono (M.F.le t) le_rfl) (M.hζ_indep t ht1' ht2) hfOpt_m
        (by rw [← hrew]; exact hi_opt)] with ω hω hE hsp
      rw [hω, M.hζ_law t ht1' ht2]
      let w := (M.invSqrt t ω)ᵀ.mulVec (M.b t (M.aStar t ω) ω)
      have hwn : tsS M t (M.aStar t ω) ω = Real.sqrt (dotProduct w w) := by
        rw [tsS, symNorm, ← M.hinvSqrt_sq t ht1' ht2 ω]
        apply congr_arg Real.sqrt
        calc dotProduct (M.b t (M.aStar t ω) ω) ((M.invSqrt t ω * (M.invSqrt t ω)ᵀ).mulVec (M.b t (M.aStar t ω) ω))
            = dotProduct (M.b t (M.aStar t ω) ω) ((M.invSqrt t ω).mulVec w) := by rw [← Matrix.mulVec_mulVec]
          _ = dotProduct w w := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hwp : 0 < dotProduct w w := Real.sqrt_pos.mp (hwn ▸ hsp)
      let wu : Fin d → ℝ := (Real.sqrt (dotProduct w w))⁻¹ • w
      have hwu : dotProduct wu wu = 1 := by
        simp only [wu, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        rw [← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hwp.le]; exact inv_mul_cancel₀ hwp.ne'
      have hsub : {z : Fin d → ℝ | dotProduct wu z > 1} ⊆ {z | gOpt (X2 ω) z} := by
        intro z hz; simp only [Set.mem_setOf_eq, gOpt, X2, dotProduct_add, dotProduct_smul,
          smul_eq_mul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at hz ⊢
        rw [hEmuT_eq] at hE
        have h1 : dotProduct (M.b t (M.aStar t ω) ω) M.μ -
            dotProduct (M.b t (M.aStar t ω) ω) (tsMuHat M.b M.r M.a t ω) ≤ M.v t * Real.sqrt (dotProduct w w) := by
          have := (abs_le.mp (hE (M.aStar t ω))).1; rw [hwn] at this; nlinarith
        have h2 : dotProduct w z = Real.sqrt (dotProduct w w) * dotProduct wu z := by
          simp only [wu, smul_dotProduct, smul_eq_mul, ← mul_assoc,
            mul_inv_cancel₀ (Real.sqrt_pos.mpr hwp).ne', one_mul]
        change dotProduct (M.b t (M.aStar t ω) ω) (tsMuHat M.b M.r M.a t ω) + M.v t * dotProduct w z > _
        have hv_pos : 0 < M.v t := lt_of_lt_of_le (by
          unfold tsEllTilde; linarith [mul_nonneg hR.le (Real.sqrt_nonneg ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (2 / δ)))]) hell_le_v
        rw [h2]
        have hstep : M.v t * Real.sqrt (dotProduct w w) < M.v t * (Real.sqrt (dotProduct w w) * dotProduct wu z) := by
          have := mul_lt_mul_of_pos_left hz (mul_pos hv_pos (Real.sqrt_pos.mpr hwp))
          linarith
        linarith
      have hm_g : MeasurableSet {z | gOpt (X2 ω) z} :=
        measurableSet_lt measurable_const (Finset.measurable_sum Finset.univ fun r _ =>
          measurable_const.mul (measurable_const.add (measurable_const.mul
            (Finset.measurable_sum Finset.univ fun c _ => measurable_const.mul (measurable_pi_apply c)))))
      have hm_wu : Measurable (fun z : Fin d → ℝ => dotProduct wu z) :=
        Finset.measurable_sum Finset.univ fun k _ => measurable_const.mul (measurable_pi_apply k)
      rw [show ∫ z, fOpt (X2 ω) z ∂(stdGaussVec d) = (stdGaussVec d).real {z | gOpt (X2 ω) z} by
        rw [show (fun z => fOpt (X2 ω) z) = Set.indicator {z | gOpt (X2 ω) z} (1 : (Fin d → ℝ) → ℝ) by
          ext z; simp only [Set.indicator_apply, Set.mem_setOf_eq, fOpt, Pi.one_apply],
          integral_indicator_one hm_g]]
      calc tsProbP ≤ (gaussianReal 0 1).real (Set.Ioi 1) := gaussian_right_tail_ge_p
        _ = (stdGaussVec d).real {z | dotProduct wu z > 1} := by
            rw [← stdGaussVec_map_dotProduct wu hwu, Measure.real, Measure.real, Measure.map_apply hm_wu measurableSet_Ioi]; rfl
        _ ≤ (stdGaussVec d).real {z | gOpt (X2 ω) z} := measureReal_mono hsub
    have hpw_pos : ∀ ω, EmuT t ω →
        Set.indicator optEv (1 : Ω → ℝ) ω - Set.indicator badM (1 : Ω → ℝ) ω ≤
          Set.indicator unsatEv (1 : Ω → ℝ) ω := by
      intro ω hE
      by_cases hu : ω ∈ unsatEv
      · simp only [Set.indicator_of_mem hu, Pi.one_apply]
        by_cases ho : ω ∈ optEv <;> by_cases hb : ω ∈ badM <;> simp [ho, hb]
      · by_cases hb : ω ∈ badM
        · by_cases ho : ω ∈ optEv <;> simp [hu, hb, ho]
        · have hno : ω ∉ optEv := by
            intro ho
            rw [hEmuT_eq] at hE
            have hsat : satSet ω (M.a t ω) := by simpa [unsatEv] using hu
            have h1 := (abs_le.mp (hE (M.a t ω))).2
            have h2 := (abs_le.mp (hMt_dev t ht1' ht2 ω (M.a t ω))).2
            have hMle : Mt t ω ≤ kConst := not_lt.mp hb
            have h3 := M.ha_max t ht1' ht2 ω (M.aStar t ω)
            simp only [satSet, tsDelta, optEv, Set.mem_setOf_eq, tsTheta, tsMuTilde] at hsat ho h3 h2
            rw [hg0_eq] at hsat
            have hMs : M.v t * Mt t ω * tsS M t (M.a t ω) ω ≤ kConst * M.v t * tsS M t (M.a t ω) ω := by
              rw [mul_comm kConst (M.v t)]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (hv_nn t ht1' ht2))
                (hS_bd t ht1' ht2 (M.a t ω) ω).1
            linarith
          simp [hu, hb, hno]
    have hpw_zero : ∀ ω, EmuT t ω → tsS M t (M.aStar t ω) ω = 0 →
        1 - Set.indicator badM (1 : Ω → ℝ) ω ≤ Set.indicator unsatEv (1 : Ω → ℝ) ω := by
      intro ω hE hsz
      by_cases hb : ω ∈ badM
      · simp [hb]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
      · have hu : ω ∈ unsatEv := by
          by_contra hnu
          rw [hEmuT_eq] at hE
          have hsat : satSet ω (M.a t ω) := by simpa [unsatEv] using hnu
          have h1 := (abs_le.mp (hE (M.a t ω))).2
          have h2 := (abs_le.mp (hMt_dev t ht1' ht2 ω (M.a t ω))).2
          have hMle : Mt t ω ≤ kConst := not_lt.mp hb
          have ho1 := hE (M.aStar t ω); have ho2 := hMt_dev t ht1' ht2 ω (M.aStar t ω)
          rw [hsz, mul_zero] at ho1 ho2
          have h3 := M.ha_max t ht1' ht2 ω (M.aStar t ω)
          simp only [satSet, tsDelta, tsTheta, tsMuTilde] at hsat h3 h2 ho2
          rw [hg0_eq] at hsat
          have hMs : M.v t * Mt t ω * tsS M t (M.a t ω) ω ≤ kConst * M.v t * tsS M t (M.a t ω) ω := by
            rw [mul_comm kConst (M.v t)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMle (hv_nn t ht1' ht2))
              (hS_bd t ht1' ht2 (M.a t ω) ω).1
          linarith [abs_nonpos_iff.mp ho1, abs_nonpos_iff.mp ho2]
        simp [hb, hu]
    have hm_Emu := hEmuT_meas t ht1' ht2
    have hm_sz : MeasurableSet[M.F (t - 1)] {ω | tsS M t (M.aStar t ω) ω = 0} := by
      rw [show {ω | tsS M t (M.aStar t ω) ω = 0} = ⋃ i : Fin N, ({ω | M.aStar t ω = i} ∩ {ω | tsS M t i ω = 0}) by ext ω; simp]
      exact MeasurableSet.iUnion fun i => ((M.haStar_meas t ht1' ht2) (measurableSet_singleton i)).inter ((hS_meas t ht1' ht2 i) (measurableSet_singleton 0))
    have hc1 := condExp_mono (m := M.F (t - 1)) ((hi_opt.sub hi_badM).indicator (M.F.le _ _ hm_Emu)) (hi_unsat.indicator (M.F.le _ _ hm_Emu))
      (Filter.Eventually.of_forall fun ω => by
        by_cases hE : EmuT t ω
        · have hm : ω ∈ {ω' | EmuT t ω'} := hE
          simp only [Set.indicator_of_mem hm, Pi.sub_apply]
          exact hpw_pos ω hE
        · have hnm : ω ∉ {ω' | EmuT t ω'} := hE
          simp only [Set.indicator_of_notMem hnm, le_refl])
    have hc2 := condExp_mono (m := M.F (t - 1)) (((integrable_const (1 : ℝ)).sub hi_badM).indicator (M.F.le _ _ (hm_Emu.inter hm_sz)))
      (hi_unsat.indicator (M.F.le _ _ (hm_Emu.inter hm_sz)))
      (Filter.Eventually.of_forall fun ω => by
        by_cases hE : EmuT t ω ∧ tsS M t (M.aStar t ω) ω = 0
        · have hm : ω ∈ {ω' | EmuT t ω'} ∩ {ω' | tsS M t (M.aStar t ω') ω' = 0} := hE
          simp only [Set.indicator_of_mem hm, Pi.sub_apply]; exact hpw_zero ω hE.1 hE.2
        · have hnm : ω ∉ {ω' | EmuT t ω'} ∩ {ω' | tsS M t (M.aStar t ω') ω' = 0} := hE
          simp only [Set.indicator_of_notMem hnm, le_refl])
    have hp_lo : (1 / 20 : ℝ) < tsProbP := tsProbP_bounds.2
    have hcon1 : P[fun _ : Ω => (1 : ℝ) | M.F (t - 1)] = fun _ => (1 : ℝ) := condExp_const (M.F.le _) 1
    filter_upwards [hc1, hc2, condExp_indicator hi_unsat hm_Emu, condExp_indicator hi_unsat (hm_Emu.inter hm_sz),
      condExp_indicator (hi_opt.sub hi_badM) hm_Emu, condExp_indicator ((integrable_const 1).sub hi_badM) (hm_Emu.inter hm_sz),
      condExp_sub hi_opt hi_badM (M.F (t - 1)), condExp_sub (integrable_const 1) hi_badM (M.F (t - 1)),
      hbadM_cond, hopt_cond] with ω hc1' hc2' hu1 hu2 hl1 hl2 hs1 hs2 hb' hop hE
    by_cases hsz : tsS M t (M.aStar t ω) ω = 0
    · have hm : ω ∈ {ω' | EmuT t ω'} ∩ {ω' | tsS M t (M.aStar t ω') ω' = 0} := ⟨hE, hsz⟩
      simp only [Set.indicator_of_mem hm] at hu2 hl2; simp only [Pi.sub_apply, hcon1] at hs2
      rw [hu2, hl2] at hc2'; linarith
    · have hsp : 0 < tsS M t (M.aStar t ω) ω := lt_of_le_of_ne (hS_bd t ht1' ht2 _ ω).1 (Ne.symm hsz)
      have hm : ω ∈ {ω' | EmuT t ω'} := hE
      simp only [Set.indicator_of_mem hm] at hu1 hl1; simp only [Pi.sub_apply] at hs1
      rw [hu1, hl1] at hc1'; linarith [hop hE hsp]
  -- Step C: Pick aBar = argmin_{i unsat} s_i(t), relate regP to uBar and wVar
  let unsatP : Fin N → Ω → Prop := fun i ω => ¬ satSet ω i
  let aBar : Ω → Fin N := fun ω => pickMinUnsatArm (fun i => unsatP i ω) (fun i => tsS M t i ω) (M.aStar t ω)
  have haStar_unsat : ∀ ω, unsatP (M.aStar t ω) ω := fun ω => by
    simp only [unsatP, satSet, tsDelta, sub_self, not_lt]
    exact mul_nonneg (le_trans zero_le_one (hg0_ge1 t ht1' ht2)) (hS_bd t ht1' ht2 _ ω).1
  have haBar_spec : ∀ ω, unsatP (aBar ω) ω ∧ ∀ i, unsatP i ω → tsS M t (aBar ω) ω ≤ tsS M t i ω :=
    fun ω => pickMinUnsatArm_spec (fun i => unsatP i ω) (fun i => tsS M t i ω) (M.aStar t ω) (haStar_unsat ω)
  have haBar_meas : Measurable[M.F (t - 1)] aBar :=
    pickMinUnsatArm_measurable unsatP (fun i => tsS M t i) (M.aStar t)
      (fun i => (measurableSet_lt (measurable_const.mul (hS_meas t ht1' ht2 i)) (hΔ_meas t ht1' ht2 i)).compl)
      (fun i => hS_meas t ht1' ht2 i) (M.haStar_meas t ht1' ht2)
  let uBar : Ω → ℝ := fun ω => min 1 (g0 t * tsS M t (aBar ω) ω)
  have huBar_meas : StronglyMeasurable[M.F (t - 1)] uBar :=
    (measurable_const.min (measurable_const.mul (by
      have hsum : (fun ω => tsS M t (aBar ω) ω) = fun ω => ∑ i : Fin N, if aBar ω = i then tsS M t i ω else 0 := by
        ext ω; simp
      change Measurable[M.F (t - 1)] (fun ω => tsS M t (aBar ω) ω)
      rw [hsum]
      exact Finset.measurable_sum Finset.univ fun i _ =>
        Measurable.ite (haBar_meas (measurableSet_singleton i)) (hS_meas t ht1' ht2 i) measurable_const))).stronglyMeasurable
  have huBar_bd : ∀ ω, 0 ≤ uBar ω ∧ uBar ω ≤ 1 := fun ω =>
    ⟨le_min zero_le_one (mul_nonneg (le_trans zero_le_one (hg0_ge1 t ht1' ht2)) (hS_bd t ht1' ht2 _ ω).1), min_le_left _ _⟩
  have hi_uBar : Integrable uBar P :=
    (integrable_const (1 : ℝ)).mono' (huBar_meas.mono (M.F.le _)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (huBar_bd ω).1]; exact (huBar_bd ω).2)
  have hE_uBar_le : ∀ᵐ ω ∂P, EmuT t ω → uBar ω ≤ 30 * P[wVar t | M.F (t - 1)] ω := by
    have hpw : ∀ ω, uBar ω * Set.indicator unsatEv (1 : Ω → ℝ) ω ≤ wVar t ω := by
      intro ω; by_cases hu : ω ∈ unsatEv
      · simp only [Set.indicator_of_mem hu, Pi.one_apply, mul_one]
        have hstep : uBar ω ≤ uVar t ω := by
          rw [huVar_eq t ω]
          exact min_le_min_left 1 (mul_le_mul_of_nonneg_left ((haBar_spec ω).2 (M.a t ω) hu)
            (le_trans zero_le_one (hg0_ge1 t ht1' ht2)))
        exact le_trans hstep (hu_le_w t ht1 ht2 ω)
      · simp only [Set.indicator_of_notMem hu, mul_zero]; exact (hw_bd t ht1 ht2 ω).1
    have hi_prod : Integrable (fun ω => uBar ω * Set.indicator unsatEv (1 : Ω → ℝ) ω) P :=
      (integrable_const (1 : ℝ)).mono'
        ((huBar_meas.mono (M.F.le _)).aestronglyMeasurable.mul hi_unsat.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => by
          by_cases hu : ω ∈ unsatEv
          · simp [hu, abs_of_nonneg (huBar_bd ω).1, (huBar_bd ω).2]
          · simp [hu])
    filter_upwards [condExp_mono (m := M.F (t - 1)) hi_prod hi_wVar (Filter.Eventually.of_forall hpw),
      condExp_mul_of_stronglyMeasurable_left huBar_meas hi_prod hi_unsat, hunsat_cond] with ω hle' hp hu hE
    have hle'' : uBar ω * P[Set.indicator unsatEv (1 : Ω → ℝ) | M.F (t - 1)] ω ≤ P[wVar t | M.F (t - 1)] ω := by
      have hp' : P[fun ω' => uBar ω' * Set.indicator unsatEv (1 : Ω → ℝ) ω' | M.F (t - 1)] ω =
          uBar ω * P[Set.indicator unsatEv (1 : Ω → ℝ) | M.F (t - 1)] ω := hp
      linarith
    nlinarith [hu hE, (huBar_bd ω).1]
  have hpw_reg : ∀ ω, regP t ω ≤ (2 + Mt t ω / kConst) * uBar ω + wVar t ω := by
    intro ω; rw [show regP t ω = if EmuT t ω then tsRegret M t ω else 0 from hregP_eq t ω]; by_cases hE : EmuT t ω
    · simp only [if_pos hE]
      rw [hEmuT_eq] at hE
      have hD1 : tsRegret M t ω ≤ 1 := M.hΔ_le_one t ht1' ht2 ω _
      have hD_bar : tsDelta M t (aBar ω) ω ≤ g0 t * tsS M t (aBar ω) ω := not_lt.mp (haBar_spec ω).1
      have hbar_lo := (abs_le.mp (hE (aBar ω))).1; have hbar_lo2 := (abs_le.mp (hMt_dev t ht1' ht2 ω (aBar ω))).1
      have ha_hi := (abs_le.mp (hE (M.a t ω))).2; have ha_hi2 := (abs_le.mp (hMt_dev t ht1' ht2 ω (M.a t ω))).2
      have hmax := M.ha_max t ht1' ht2 ω (aBar ω)
      have hlin : tsRegret M t ω ≤ g0 t * tsS M t (aBar ω) ω +
          (M.v t * Mt t ω + tsEllTilde d R δ t) * tsS M t (aBar ω) ω +
          (M.v t * Mt t ω + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω := by
        simp only [tsRegret, tsDelta, tsTheta, tsMuTilde] at *; linarith
      have ht1_le : min 1 (g0 t * tsS M t (aBar ω) ω) = uBar ω := rfl
      have hMnn : 0 ≤ Mt t ω := by rw [hMt_eq]; exact hMfn_nn _ _
      have hmul_le : M.v t * Mt t ω + tsEllTilde d R δ t ≤ (1 + Mt t ω / kConst) * g0 t := by
        rw [hg0_eq]; have hvn := hv_nn t ht1' ht2
        have hkv : M.v t * Mt t ω = (Mt t ω / kConst) * (kConst * M.v t) := by field_simp [hk_pos.ne']
        have hle_e : 0 ≤ (Mt t ω / kConst) * tsEllTilde d R δ t :=
          mul_nonneg (div_nonneg hMnn hk_pos.le) (by
            unfold tsEllTilde; linarith [mul_nonneg hR.le (Real.sqrt_nonneg ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (2 / δ)))])
        have hkv_nn : 0 ≤ kConst * M.v t := mul_nonneg hk_pos.le hvn
        calc M.v t * Mt t ω + tsEllTilde d R δ t
            = (Mt t ω / kConst) * (kConst * M.v t) + tsEllTilde d R δ t := by rw [hkv]
          _ ≤ (1 + Mt t ω / kConst) * (kConst * M.v t + tsEllTilde d R δ t) := by linarith
      have h2nd : min 1 ((M.v t * Mt t ω + tsEllTilde d R δ t) * tsS M t (aBar ω) ω) ≤
          (1 + Mt t ω / kConst) * uBar ω := by
        have hstep1 := min_le_min_left 1 (mul_le_mul_of_nonneg_right hmul_le (hS_bd t ht1' ht2 (aBar ω) ω).1)
        have hx_nn : 0 ≤ g0 t * tsS M t (aBar ω) ω :=
          mul_nonneg (le_trans zero_le_one (hg0_ge1 t ht1' ht2)) (hS_bd t ht1' ht2 _ ω).1
        have hc_ge1 : 1 ≤ 1 + Mt t ω / kConst := by
          linarith [div_nonneg hMnn hk_pos.le]
        have hstep2 : min 1 ((1 + Mt t ω / kConst) * (g0 t * tsS M t (aBar ω) ω)) ≤
            (1 + Mt t ω / kConst) * uBar ω := min_one_mul_le hx_nn hc_ge1
        rw [mul_assoc] at hstep1
        exact le_trans hstep1 hstep2
      have h3rd : min 1 ((M.v t * Mt t ω + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω) ≤ wVar t ω := by
        rw [hwVar_eq t ω]
        exact min_le_min_left 1 (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hk_pos.le (hv_nn t ht1' ht2)]) (hS_bd t ht1' ht2 _ ω).1)
      have hmin_add : ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → min 1 (a + b + c) ≤ min 1 a + min 1 b + min 1 c := by
        intro a b c ha hb hc
        by_cases h1 : 1 ≤ a; · rw [min_eq_left h1]; linarith [min_le_left 1 (a+b+c), le_min zero_le_one hb, le_min zero_le_one hc]
        by_cases h2 : 1 ≤ b; · rw [min_eq_left h2]; linarith [min_le_left 1 (a+b+c), le_min zero_le_one ha, le_min zero_le_one hc]
        by_cases h3 : 1 ≤ c; · rw [min_eq_left h3]; linarith [min_le_left 1 (a+b+c), le_min zero_le_one ha, le_min zero_le_one hb]
        rw [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2), min_eq_right (le_of_not_ge h3)]
        exact min_le_right _ _
      have hm1 : tsRegret M t ω ≤ min 1 (g0 t * tsS M t (aBar ω) ω) +
          min 1 ((M.v t * Mt t ω + tsEllTilde d R δ t) * tsS M t (aBar ω) ω) +
          min 1 ((M.v t * Mt t ω + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω) :=
        le_trans (le_min hD1 hlin) (hmin_add _ _ _
          (mul_nonneg (le_trans zero_le_one (hg0_ge1 t ht1' ht2)) (hS_bd t ht1' ht2 _ ω).1)
          (mul_nonneg (by unfold tsEllTilde; linarith [mul_nonneg (hv_nn t ht1' ht2) hMnn, mul_nonneg hR.le (Real.sqrt_nonneg ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (2 / δ)))]) (hS_bd t ht1' ht2 _ ω).1)
          (mul_nonneg (by unfold tsEllTilde; linarith [mul_nonneg (hv_nn t ht1' ht2) hMnn, mul_nonneg hR.le (Real.sqrt_nonneg ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (2 / δ)))]) (hS_bd t ht1' ht2 _ ω).1))
      linarith
    · simp only [if_neg hE]
      have hMnn : 0 ≤ Mt t ω := by rw [hMt_eq]; exact hMfn_nn _ _
      exact add_nonneg (mul_nonneg (by linarith [div_nonneg hMnn hk_pos.le]) (huBar_bd ω).1) (hw_bd t ht1 ht2 ω).1
  have hi_M_uBar : Integrable (fun ω => (2 + Mt t ω / kConst) * uBar ω) P :=
    ((integrable_const (2 : ℝ)).add (hMt_int.div_const kConst)).mono'
      (((integrable_const (2 : ℝ)).add (hMt_int.div_const kConst)).aestronglyMeasurable.mul (huBar_meas.mono (M.F.le _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        have hMnn : 0 ≤ Mt t ω := by rw [hMt_eq]; exact hMfn_nn _ _
        have hnn : 0 ≤ 2 + Mt t ω / kConst := by linarith [div_nonneg hMnn hk_pos.le]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (huBar_bd ω).1]
        calc (2 + Mt t ω / kConst) * uBar ω ≤ (2 + Mt t ω / kConst) * 1 :=
              mul_le_mul_of_nonneg_left (huBar_bd ω).2 hnn
          _ = 2 + Mt t ω / kConst := mul_one _)
  have hi_Mu : Integrable (fun ω => uBar ω * Mt t ω) P :=
    hMt_int.mono' ((huBar_meas.mono (M.F.le _)).aestronglyMeasurable.mul hMt_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => by
        have hMnn : 0 ≤ Mt t ω := by rw [hMt_eq]; exact hMfn_nn _ _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (huBar_bd ω).1, abs_of_nonneg hMnn]
        calc uBar ω * Mt t ω ≤ 1 * Mt t ω := mul_le_mul_of_nonneg_right (huBar_bd ω).2 hMnn
          _ = Mt t ω := one_mul _)
  have hpull_M := condExp_mul_of_stronglyMeasurable_left huBar_meas hi_Mu hMt_int
  have hrew_M : (fun ω => (2 + Mt t ω / kConst) * uBar ω) =
      fun ω => 2 * uBar ω + kConst⁻¹ * (uBar ω * Mt t ω) := by ext ω; ring
  have hregP_zero : ∀ᵐ ω ∂P, ¬ EmuT t ω → P[regP t | M.F (t - 1)] ω = 0 := by
    have hreg_int : Integrable (tsRegret M t) P :=
      (integrable_const (1 : ℝ)).mono' (by
        have hsum : tsRegret M t = fun ω => ∑ i : Fin N, if M.a t ω = i then tsDelta M t i ω else 0 := by ext ω; simp [tsRegret]
        rw [hsum]; exact (Finset.measurable_sum _ fun i _ =>
          Measurable.ite (((M.ha_meas' t ht1' ht2).mono (M.hFF' t ht1' ht2).2 le_rfl) (measurableSet_singleton i))
            ((hΔ_meas t ht1' ht2 i).mono (M.F.mono (Nat.sub_le t 1)) le_rfl) measurable_const).mono (M.F.le t) le_rfl |>.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, show tsRegret M t ω = tsDelta M t (M.a t ω) ω from rfl,
            abs_of_nonneg (by unfold tsDelta; exact sub_nonneg.mpr (M.haStar_max t ht1' ht2 ω _))]
          exact M.hΔ_le_one t ht1' ht2 ω _)
    have hi_ind := condExp_indicator hreg_int (hEmuT_meas t ht1' ht2)
    rw [show regP t = Set.indicator {ω | EmuT t ω} (tsRegret M t) by
      ext ω; rw [hregP_eq t ω]; simp [Set.indicator]]
    filter_upwards [hi_ind] with ω hω hnot; rw [hω, Set.indicator_of_notMem hnot]
  have hw_nn : ∀ᵐ ω ∂P, 0 ≤ P[wVar t | M.F (t - 1)] ω := by
    have := condExp_mono (m := M.F (t - 1)) (integrable_const (0 : ℝ)) hi_wVar (Filter.Eventually.of_forall fun ω => (hw_bd t ht1 ht2 ω).1)
    rwa [condExp_const (M.F.le _) (0 : ℝ)] at this
  have hcb : P[fun ω => 2 * uBar ω | M.F (t - 1)] = fun ω => 2 * uBar ω :=
    condExp_of_stronglyMeasurable (M.F.le _) (huBar_meas.const_mul 2) (hi_uBar.const_mul 2)
  have hce_le := condExp_mono (m := M.F (t - 1)) hi_regP (hi_M_uBar.add hi_wVar) (Filter.Eventually.of_forall hpw_reg)
  have ha1 := condExp_add hi_M_uBar hi_wVar (M.F (t - 1))
  rw [hrew_M] at ha1
  have ha2 := condExp_add (hi_uBar.const_mul 2) (hi_Mu.const_mul kConst⁻¹) (M.F (t - 1))
  have hcM : P[fun ω => kConst⁻¹ * (uBar ω * Mt t ω) | M.F (t - 1)] =ᵐ[P]
      fun ω => kConst⁻¹ * P[fun ω' => uBar ω' * Mt t ω' | M.F (t - 1)] ω := by
    have hsm := condExp_smul kConst⁻¹ (fun ω => uBar ω * Mt t ω) (M.F (t - 1)) (μ := P)
    change P[fun ω => kConst⁻¹ * (uBar ω * Mt t ω) | M.F (t - 1)] =ᵐ[P]
      fun ω => kConst⁻¹ * P[fun ω' => uBar ω' * Mt t ω' | M.F (t - 1)] ω at hsm
    exact hsm
  filter_upwards [hce_le, ha1, ha2, hcM, hpull_M, hMt_cond, hE_uBar_le, hregP_zero, hw_nn] with
    ω h1 h2 h3 h4 h5 hMc huB hrz hwn
  by_cases hE : EmuT t ω
  · simp only [Pi.add_apply, hcb] at h2 h3
    have hterm : kConst⁻¹ * (uBar ω * P[Mt t | M.F (t - 1)] ω) ≤ (1 / 2) * uBar ω := by
      have := mul_le_mul_of_nonneg_left hMc (huBar_bd ω).1
      have := mul_le_mul_of_nonneg_left this (inv_pos.mpr hk_pos).le
      have hkk : kConst⁻¹ * (uBar ω * (kConst / 2)) = (1 / 2) * uBar ω := by field_simp [hk_pos.ne']
      linarith
    have h3' : P[fun ω' => 2 * uBar ω' + kConst⁻¹ * (uBar ω' * Mt t ω') | M.F (t - 1)] ω =
        2 * uBar ω + P[fun ω' => kConst⁻¹ * (uBar ω' * Mt t ω') | M.F (t - 1)] ω := h3
    have h5' : P[fun ω' => uBar ω' * Mt t ω' | M.F (t - 1)] ω =
        uBar ω * P[Mt t | M.F (t - 1)] ω := h5
    rw [hrew_M] at h1
    rw [h2, h3', h4, h5'] at h1
    linarith [huB hE, (huBar_bd ω).1]
  · rw [hrz hE]; linarith

private lemma claim1_G2_bound {d N T t0 : ℕ} {R δ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (ht0_ge1 : 1 ≤ t0) (ht0_le_T : t0 ≤ T)
    (regP : ℕ → Ω → ℝ)
    (hregP_meas : ∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (regP t))
    (hregP_bd : ∀ t, t0 ≤ t → t ≤ T → ∀ ω, 0 ≤ regP t ω ∧ regP t ω ≤ 1) :
    P.real {ω | ∑ t ∈ Finset.Icc t0 T, (regP t ω - P[regP t | M.F (t - 1)] ω) ≥
      Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ))} ≤ δ / 4 := by
  let K : ℕ := T - (t0 - 1)
  have hKT : t0 - 1 + K = T := by omega
  let cClamp : ℕ → Ω → ℝ := fun t ω => max 0 (min 1 (P[regP t | M.F (t - 1)] ω))
  have hc_ae : ∀ t, t0 ≤ t → t ≤ T → cClamp t =ᵐ[P] P[regP t | M.F (t - 1)] := fun t h1 h2 => by
    have hr : Integrable (regP t) P :=
      (integrable_const (1 : ℝ)).mono' ((hregP_meas t h1 h2).mono (M.F.le t)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hregP_bd t h1 h2 ω).1]; exact (hregP_bd t h1 h2 ω).2)
    have hlo := condExp_mono (m := M.F (t - 1)) (integrable_const (0 : ℝ)) hr (Filter.Eventually.of_forall fun ω => (hregP_bd t h1 h2 ω).1)
    have hhi := condExp_mono (m := M.F (t - 1)) hr (integrable_const (1 : ℝ)) (Filter.Eventually.of_forall fun ω => (hregP_bd t h1 h2 ω).2)
    rw [condExp_const (M.F.le _) (0 : ℝ)] at hlo; rw [condExp_const (M.F.le _) (1 : ℝ)] at hhi
    filter_upwards [hlo, hhi] with ω hl hh; simp [cClamp, min_eq_right hh, max_eq_right hl]
  let Acl : ℕ → Ω → ℝ := fun k ω => ∑ t ∈ Finset.Icc t0 (t0 - 1 + k), (regP t ω - cClamp t ω)
  let Fs : Filtration ℕ _ :=
    { seq := fun k => M.F (t0 - 1 + k)
      mono' := fun i j hij => M.F.mono (by omega)
      le' := fun k => M.F.le _ }
  have hAcl_ae : Acl K =ᵐ[P] fun ω => ∑ t ∈ Finset.Icc t0 T, (regP t ω - P[regP t | M.F (t - 1)] ω) := by
    have hall : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc t0 T, cClamp t ω = P[regP t | M.F (t - 1)] ω :=
      (ae_ball_iff (Finset.countable_toSet (Finset.Icc t0 T))).mpr fun t ht =>
        hc_ae t (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
    filter_upwards [hall] with ω hω; simp only [Acl, hKT]
    exact Finset.sum_congr rfl fun t ht => by rw [hω t ht]
  have hsm_c : ∀ t, StronglyMeasurable[M.F (t - 1)] (cClamp t) := fun t =>
    let hcm : Measurable[M.F (t - 1)] (P[regP t | M.F (t - 1)]) :=
      (stronglyMeasurable_condExp (m := M.F (t - 1)) (μ := P) (f := regP t)).measurable
    (measurable_const.max (measurable_const.min hcm)).stronglyMeasurable
  have hAz := prove_claim_8 Ω P Fs Acl (fun _ => 1) K (Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ)))
    (fun k hk => Finset.stronglyMeasurable_fun_sum (Finset.Icc t0 (t0 - 1 + k)) fun t ht => by
      have htm := Finset.mem_Icc.mp ht
      exact ((hregP_meas t htm.1 (by omega)).mono (M.F.mono htm.2)).sub
        ((hsm_c t).mono (M.F.mono (show t - 1 ≤ t0 - 1 + k by omega))))
    (fun k hk => by
      have hind : ∀ s : Finset ℕ, (∀ t ∈ s, t0 ≤ t ∧ t ≤ T) →
          Integrable (fun ω => ∑ t ∈ s, (regP t ω - cClamp t ω)) P := fun s =>
        Finset.induction_on s (fun _ => by simp) fun a s ha ih hsub => by
          have hta := hsub a (Finset.mem_insert_self a s)
          have hr : Integrable (regP a) P :=
            (integrable_const (1 : ℝ)).mono' ((hregP_meas a hta.1 hta.2).mono (M.F.le a)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hregP_bd a hta.1 hta.2 ω).1]; exact (hregP_bd a hta.1 hta.2 ω).2)
          have hc : Integrable (cClamp a) P :=
            (integrable_const (1 : ℝ)).mono' ((hsm_c a).mono (M.F.le (a - 1))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_left _ _))
          have hrew : (fun ω => ∑ t ∈ insert a s, (regP t ω - cClamp t ω)) =
              fun ω => (regP a ω - cClamp a ω) + ∑ t ∈ s, (regP t ω - cClamp t ω) := by
            ext ω; exact Finset.sum_insert ha
          rw [hrew]; exact (hr.sub hc).add (ih fun t ht => hsub t (Finset.mem_insert_of_mem ht))
      exact hind _ fun t ht => by have htm := Finset.mem_Icc.mp ht; exact ⟨htm.1, by omega⟩)
    (fun k hk1 hk2 => by
      have hidx : t0 - 1 + k - 1 = t0 - 1 + (k - 1) := by omega
      have hdiff : (fun ω => Acl k ω - Acl (k - 1) ω) =
          fun ω => regP (t0 - 1 + k) ω - cClamp (t0 - 1 + k) ω := by
        ext ω; unfold Acl
        rw [show t0 - 1 + k = t0 - 1 + (k - 1) + 1 by omega,
          Finset.sum_Icc_succ_top (f := fun t => regP t ω - cClamp t ω) (by omega)]; ring
      rw [hdiff]
      let tk : ℕ := t0 - 1 + k
      change P[fun ω => regP tk ω - cClamp tk ω | M.F (t0 - 1 + (k - 1))] ≤ᵐ[P] 0
      have hcongr : P[fun ω => regP tk ω - cClamp tk ω | M.F (t0 - 1 + (k - 1))] =ᵐ[P]
          P[regP tk - P[regP tk | M.F (t0 - 1 + (k - 1))] | M.F (t0 - 1 + (k - 1))] :=
        condExp_congr_ae (by filter_upwards [hc_ae tk (by omega) (by omega)] with ω hω; rw [Pi.sub_apply, hω, hidx])
      have hr : Integrable (regP tk) P :=
        (integrable_const (1 : ℝ)).mono' ((hregP_meas tk (by omega) (by omega)).mono (M.F.le tk)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (hregP_bd tk (by omega) (by omega) ω).1]; exact (hregP_bd tk (by omega) (by omega) ω).2)
      have hci : Integrable (P[regP tk | M.F (t0 - 1 + (k - 1))]) P :=
        integrable_condExp (m := M.F (t0 - 1 + (k - 1))) (f := regP tk)
      have hs : P[regP tk - P[regP tk | M.F (t0 - 1 + (k - 1))] | M.F (t0 - 1 + (k - 1))] =ᵐ[P]
          P[regP tk | M.F (t0 - 1 + (k - 1))] - P[P[regP tk | M.F (t0 - 1 + (k - 1))] | M.F (t0 - 1 + (k - 1))] :=
        condExp_sub hr hci (M.F (t0 - 1 + (k - 1)))
      have hi : P[P[regP tk | M.F (t0 - 1 + (k - 1))] | M.F (t0 - 1 + (k - 1))] =
          P[regP tk | M.F (t0 - 1 + (k - 1))] :=
        condExp_of_stronglyMeasurable (M.F.le _) (stronglyMeasurable_condExp (m := M.F (t0 - 1 + (k - 1))) (f := regP tk)) hci
      filter_upwards [hcongr, hs] with ω hc' hω
      change P[fun ω' => regP tk ω' - cClamp tk ω' | M.F (t0 - 1 + (k - 1))] ω ≤ 0
      rw [hc', hω, hi, Pi.sub_apply, sub_self])
    (fun k hk1 hk2 ω => by
      have hdiff : Acl k ω - Acl (k - 1) ω = regP (t0 - 1 + k) ω - cClamp (t0 - 1 + k) ω := by
        unfold Acl; rw [show t0 - 1 + k = t0 - 1 + (k - 1) + 1 by omega,
          Finset.sum_Icc_succ_top (f := fun t => regP t ω - cClamp t ω) (by omega)]; ring
      rw [hdiff, abs_le]; constructor <;> linarith [hregP_bd (t0 - 1 + k) (by omega) (by omega) ω,
        le_max_left (0 : ℝ) (min 1 (P[regP (t0 - 1 + k) | M.F (t0 - 1 + k - 1)] ω)),
        max_le (zero_le_one : (0 : ℝ) ≤ 1) (min_le_left 1 (P[regP (t0 - 1 + k) | M.F (t0 - 1 + k - 1)] ω))])
    (Real.sqrt_nonneg _)
  have hAcl0 : ∀ ω, Acl 0 ω = 0 := fun ω => by simp [Acl, Finset.Icc_eq_empty (by omega : ¬ (t0 ≤ t0 - 1))]
  simp only [hAcl0, sub_zero, Finset.sum_const, Nat.card_Icc, one_pow, nsmul_eq_mul, mul_one] at hAz
  have hpeq : P.real {ω | ∑ t ∈ Finset.Icc t0 T, (regP t ω - P[regP t | M.F (t - 1)] ω) ≥
      Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ))} =
      P.real {ω | Acl K ω ≥ Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ))} := by
    unfold Measure.real; congr 1; apply measure_congr; filter_upwards [hAcl_ae] with ω hω; simp [hω]
  rw [hpeq]
  have hK_pos : (0 : ℝ) < ((K + 1 - 1 : ℕ) : ℝ) := by simp; omega
  have hK_le' : ((K + 1 - 1 : ℕ) : ℝ) ≤ (T : ℝ) := by simp; exact_mod_cast (by omega : K ≤ T)
  refine le_trans hAz ?_
  have hlog4_nn : 0 ≤ Real.log (4 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  rw [Real.sq_sqrt (by positivity)]
  have hdiv_ge : Real.log (4 / δ) ≤ (2 * (T : ℝ) * Real.log (4 / δ)) / (2 * ((K + 1 - 1 : ℕ) : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  calc Real.exp (-(2 * (T : ℝ) * Real.log (4 / δ)) / (2 * ((K + 1 - 1 : ℕ) : ℝ)))
      ≤ Real.exp (-(Real.log (4 / δ))) := Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hdiv_ge)
    _ = δ / 4 := by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

private lemma claim1_wvar_sum_bound {d N T t0 : ℕ} {R δ Brate kConst Bnd1 Bnd2 : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P)
    (hd : 1 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 2 ≤ T)
    (ht0_ge5 : 5 ≤ t0) (ht0_le_T : t0 ≤ T) (ht0_geR : Real.exp (1 / R ^ 2) ≤ (t0 : ℝ))
    (hv : (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) ∨ (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ T))
    (hdR : (1 : ℝ) ≤ (d : ℝ)) (hlogT_pos : 0 < Real.log (T : ℝ)) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ))
    (hlogδ_pos : 0 < Real.log (1 / δ)) (hlog8_le_T : Real.log (8 / δ) ≤ (T : ℝ))
    (hBrate_ge : (1 / 2 : ℝ) ≤ Brate) (branchD : Bool)
    (hbranchD_eq : branchD = decide ((d : ℝ) ≤ 4 * Real.log (2 * (N : ℝ))))
    (hBrate_eq : Brate = if branchD then (d : ℝ) / 2 else Real.log (2 * (N : ℝ)))
    (hk_pos : 0 < kConst) (hk_le_min : kConst ≤ 16 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))))
    (hmin_ge_half : (1 / 2 : ℝ) ≤ min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))))
    (hmin_eq_Bnd : min Bnd1 Bnd2 = (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
      Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))))
    (Mt : ℕ → Ω → ℝ) (hMt_nn : ∀ t ω, 0 ≤ Mt t ω)
    (wVar : ℕ → Ω → ℝ) (hwVar_eq : ∀ t ω, wVar t ω =
      min 1 ((kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω))
    (ω : Ω) (hG4 : ∑ t ∈ Finset.Icc t0 T, (Mt t ω) ^ 2 < 4 * (T : ℝ) * Brate + 4 * Real.log (8 / δ)) :
    ∑ t ∈ Finset.Icc t0 T, wVar t ω ≤ 156 * R * min Bnd1 Bnd2 := by
  -- Bound ∑ wVar t using Cauchy-Schwarz and elliptical potential lemma!
  have hv_T_eq : M.v T = tsV d R δ T := by rcases hv with h | h <;> exact h T (by omega) le_rfl
  have hv_T_le : M.v T ≤ 3 * R * Real.sqrt (d : ℝ) * (Real.sqrt (Real.log (T : ℝ)) + Real.sqrt (Real.log (1 / δ))) := by
    rw [hv_T_eq]; unfold tsV
    rw [show 9 * (d : ℝ) * Real.log ((T : ℝ) / δ) = 9 * (d : ℝ) * (Real.log (T : ℝ) + Real.log (1 / δ)) by
      rw [show (T : ℝ) / δ = (T : ℝ) * (1 / δ) by ring, Real.log_mul (by positivity) (by positivity)],
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by norm_num]
    have : Real.sqrt (Real.log (T : ℝ) + Real.log (1 / δ)) ≤
        Real.sqrt (Real.log (T : ℝ)) + Real.sqrt (Real.log (1 / δ)) := by
      rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hlogT_pos.le, Real.sq_sqrt hlogδ_pos.le]
      nlinarith [Real.sqrt_nonneg (Real.log (T : ℝ)), Real.sqrt_nonneg (Real.log (1 / δ))]
    have hmul := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * R * Real.sqrt (d : ℝ))
    linarith [hmul]
  have hpot_sq : ∑ t ∈ Finset.Icc t0 T, (tsS M t (M.a t ω) ω) ^ 2 ≤ 4 * (d : ℝ) * Real.log (T : ℝ) := by
    have hlog_bd : Real.log (1 + (T : ℝ) / (d : ℝ)) ≤ 2 * Real.log (T : ℝ) := by
      have hT2 : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have h1 : 1 + (T : ℝ) / (d : ℝ) ≤ (T : ℝ) ^ (2 : ℕ) := by
        nlinarith [div_le_self (by positivity : (0 : ℝ) ≤ T) hdR]
      calc _ ≤ Real.log ((T : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by positivity) h1
        _ = 2 * Real.log (T : ℝ) := by rw [Real.log_pow]; norm_num
    have hfull := elliptical_potential_sq_bound hd (fun τ i => M.b τ i ω) (fun τ => M.a τ ω)
      (fun τ hτ1 hτ2 => M.hb_norm τ hτ1 hτ2 _ ω)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
      fun _ _ _ => sq_nonneg _) (le_trans hfull (by nlinarith))
  have hsum_s : ∑ t ∈ Finset.Icc t0 T, tsS M t (M.a t ω) ω ≤
      2 * Real.sqrt (d : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (Real.log (T : ℝ)) := by
    have hcs : (∑ t ∈ Finset.Icc t0 T, tsS M t (M.a t ω) ω) ^ 2 ≤
        ((Finset.Icc t0 T).card : ℝ) * ∑ t ∈ Finset.Icc t0 T, (tsS M t (M.a t ω) ω) ^ 2 := by
      have h0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc t0 T) (fun _ => (1 : ℝ)) (fun t => tsS M t (M.a t ω) ω)
      simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h0
    have hcard : ((Finset.Icc t0 T).card : ℝ) ≤ (T : ℝ) := by
      simp only [Nat.card_Icc]; exact_mod_cast (by omega : T + 1 - t0 ≤ T)
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => (show 0 ≤ tsS M _ (M.a _ ω) ω from Real.sqrt_nonneg _))]
    calc _ ≤ Real.sqrt ((T : ℝ) * (4 * (d : ℝ) * Real.log (T : ℝ))) :=
          Real.sqrt_le_sqrt (le_trans hcs (mul_le_mul hcard hpot_sq
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
      _ = 2 * Real.sqrt (d : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (Real.log (T : ℝ)) := by
          rw [show (T : ℝ) * (4 * (d : ℝ) * Real.log (T : ℝ)) = 4 * (d : ℝ) * (T : ℝ) * Real.log (T : ℝ) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
            show Real.sqrt 4 = 2 by norm_num]
  have hsum_Ms : ∑ t ∈ Finset.Icc t0 T, Mt t ω * tsS M t (M.a t ω) ω ≤
      16 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
        Real.sqrt (d : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (Real.log (T : ℝ)) := by
    have hcs : (∑ t ∈ Finset.Icc t0 T, Mt t ω * tsS M t (M.a t ω) ω) ^ 2 ≤
        (∑ t ∈ Finset.Icc t0 T, (Mt t ω) ^ 2) * (∑ t ∈ Finset.Icc t0 T, (tsS M t (M.a t ω) ω) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hM2_le : ∑ t ∈ Finset.Icc t0 T, (Mt t ω) ^ 2 ≤
        64 * (min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ)))) ^ 2 * (T : ℝ) := by
      have hB_le : 4 * (T : ℝ) * Brate + 4 * Real.log (8 / δ) ≤ 12 * (T : ℝ) * Brate := by nlinarith
      have hB_min : Brate ≤ 4 * (min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ)))) ^ 2 := by
        rw [hBrate_eq, hbranchD_eq]
        by_cases hcmp : (d : ℝ) ≤ 4 * Real.log (2 * (N : ℝ))
        · simp only [hcmp, decide_true, ite_true]
          by_cases hm : Real.sqrt (d : ℝ) ≤ Real.sqrt (Real.log (N : ℝ))
          · rw [min_eq_left hm, Real.sq_sqrt (by positivity)]; linarith
          · rw [min_eq_right (le_of_not_ge hm), Real.sq_sqrt hlogN_pos.le]; linarith
        · simp only [hcmp, decide_false, Bool.false_eq_true, ite_false]
          have hcmp' : 4 * Real.log (2 * (N : ℝ)) < (d : ℝ) := lt_of_not_ge hcmp
          by_cases hm : Real.sqrt (d : ℝ) ≤ Real.sqrt (Real.log (N : ℝ))
          · rw [min_eq_left hm, Real.sq_sqrt (by positivity)]; linarith
          · rw [min_eq_right (le_of_not_ge hm), Real.sq_sqrt hlogN_pos.le]; linarith
      nlinarith
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun t _ => mul_nonneg (hMt_nn t ω) (show 0 ≤ tsS M t (M.a t ω) ω from Real.sqrt_nonneg _))]
    calc _ ≤ Real.sqrt ((64 * (min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ)))) ^ 2 * (T : ℝ)) *
            (4 * (d : ℝ) * Real.log (T : ℝ))) :=
          Real.sqrt_le_sqrt (le_trans hcs (mul_le_mul hM2_le hpot_sq
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)))
      _ = 16 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
            Real.sqrt (d : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (Real.log (T : ℝ)) := by
          have hrew : (64 * (min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ)))) ^ 2 * (T : ℝ)) *
              (4 * (d : ℝ) * Real.log (T : ℝ)) =
              (16 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
                Real.sqrt (d : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (Real.log (T : ℝ))) ^ 2 := by
            have h1 : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt (by positivity)
            have h2 : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt (by positivity)
            have h3 : Real.sqrt (Real.log (T : ℝ)) ^ 2 = Real.log (T : ℝ) := Real.sq_sqrt hlogT_pos.le
            rw [mul_pow, mul_pow, mul_pow, mul_pow, h1, h2, h3]; ring
          rw [hrew, Real.sqrt_sq (by positivity)]
  have hsum_w : ∑ t ∈ Finset.Icc t0 T, wVar t ω ≤ 156 * R * min Bnd1 Bnd2 := by
    have hw_le : ∀ t ∈ Finset.Icc t0 T, wVar t ω ≤
        (kConst + 1) * M.v T * tsS M t (M.a t ω) ω + M.v T * (Mt t ω * tsS M t (M.a t ω) ω) := by
      intro t ht; have htm := Finset.mem_Icc.mp ht
      have hv_m : M.v t ≤ M.v T := by
        rcases hv with h | h
        · have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [h t (by omega) htm.2, h T (by omega) le_rfl]; unfold tsV
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
            (Real.log_le_log (div_pos ht_pos hδ0) (div_le_div_of_nonneg_right (by exact_mod_cast htm.2) hδ0.le))
            (by positivity))) hR.le
        · rw [h t (by omega) htm.2, h T (by omega) le_rfl]
      have he_le : tsEllTilde d R δ t ≤ M.v T :=
        le_trans (tsEllTilde_le_tsV hd hR hδ0 hδ1 (le_trans ht0_ge5 htm.1) (le_trans ht0_geR (by exact_mod_cast htm.1)))
          (by have hvT : M.v T = tsV d R δ T := by rcases hv with h | h <;> exact h T (by omega) le_rfl
              have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [hvT]; unfold tsV
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
                (Real.log_le_log (div_pos ht_pos hδ0) (div_le_div_of_nonneg_right (by exact_mod_cast htm.2) hδ0.le))
                (by positivity))) hR.le)
      rw [hwVar_eq t ω]; refine le_trans (min_le_right _ _) ?_
      have hsn : 0 ≤ tsS M t (M.a t ω) ω := Real.sqrt_nonneg _
      have hmn : 0 ≤ Mt t ω := hMt_nn t ω
      have hc_le : kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t ≤
          (kConst + 1) * M.v T + M.v T * Mt t ω := by
        have h1 : kConst * M.v t ≤ kConst * M.v T := mul_le_mul_of_nonneg_left hv_m hk_pos.le
        have h2 : Mt t ω * M.v t ≤ Mt t ω * M.v T := mul_le_mul_of_nonneg_left hv_m hmn
        linarith
      calc (kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω
          ≤ ((kConst + 1) * M.v T + M.v T * Mt t ω) * tsS M t (M.a t ω) ω :=
            mul_le_mul_of_nonneg_right hc_le hsn
        _ = (kConst + 1) * M.v T * tsS M t (M.a t ω) ω + M.v T * (Mt t ω * tsS M t (M.a t ω) ω) := by ring
    have hk1_le : kConst + 1 ≤ 18 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) := by linarith
    have hcomb_s : (kConst + 1) * ∑ t ∈ Finset.Icc t0 T, tsS M t (M.a t ω) ω +
        ∑ t ∈ Finset.Icc t0 T, Mt t ω * tsS M t (M.a t ω) ω ≤
        52 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
          Real.sqrt (d : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (Real.log (T : ℝ)) := by
      have h1 := mul_le_mul hk1_le hsum_s (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)
      linarith [h1, hsum_Ms]
    have hprod_eq :
        (3 * R * Real.sqrt (d : ℝ) * (Real.sqrt (Real.log (T : ℝ)) + Real.sqrt (Real.log (1 / δ)))) *
        (52 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
          Real.sqrt (d : ℝ) * Real.sqrt (T : ℝ) * Real.sqrt (Real.log (T : ℝ))) =
        156 * R * min Bnd1 Bnd2 := by
      rw [hmin_eq_Bnd]
      have hsd : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt (by positivity)
      have hsl : Real.sqrt (Real.log (T : ℝ)) * (Real.sqrt (Real.log (T : ℝ)) + Real.sqrt (Real.log (1 / δ))) =
          Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)) := by
        rw [mul_add, Real.mul_self_sqrt hlogT_pos.le, ← Real.sqrt_mul hlogT_pos.le]
      calc _ = 156 * R * (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) *
              min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) * Real.sqrt (T : ℝ) *
              (Real.sqrt (Real.log (T : ℝ)) * (Real.sqrt (Real.log (T : ℝ)) + Real.sqrt (Real.log (1 / δ)))) := by ring
        _ = _ := by rw [hsd, hsl]; ring
    calc ∑ t ∈ Finset.Icc t0 T, wVar t ω
        ≤ ∑ t ∈ Finset.Icc t0 T, ((kConst + 1) * M.v T * tsS M t (M.a t ω) ω +
            M.v T * (Mt t ω * tsS M t (M.a t ω) ω)) := Finset.sum_le_sum hw_le
      _ = M.v T * ((kConst + 1) * ∑ t ∈ Finset.Icc t0 T, tsS M t (M.a t ω) ω +
            ∑ t ∈ Finset.Icc t0 T, Mt t ω * tsS M t (M.a t ω) ω) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ _ := mul_le_mul hv_T_le hcomb_s
            (add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
              (Finset.sum_nonneg fun _ _ => mul_nonneg (hMt_nn _ ω) (Real.sqrt_nonneg _)))
            (by positivity)
      _ = 156 * R * min Bnd1 Bnd2 := hprod_eq
  exact hsum_w


private lemma claim1_num_bounds {d N T : ℕ} {δ : ℝ}
    (hd : 1 ≤ d) (hN2 : 2 ≤ N) (hT : 2 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let Bnd1 : ℝ := (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
      (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))
    let Bnd2 : ℝ := (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (N : ℝ)) *
      (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))
    (1 : ℝ) ≤ (d : ℝ) ∧ 0 < Real.log (T : ℝ) ∧ 0 < Real.log (N : ℝ) ∧
    0 < Real.log (1 / δ) ∧
    min Bnd1 Bnd2 = (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
      Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) ∧
    (1 / 2 : ℝ) ≤ min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) ∧
    (1 / 2 : ℝ) ≤ min Bnd1 Bnd2 ∧
    Real.sqrt ((T : ℝ) * Real.log (8 / δ)) ≤ 12 * min Bnd1 Bnd2 ∧
    Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) ∧
    (1 : ℝ) < Real.log (2 * (N : ℝ)) ∧
    Real.log (4 / δ) ≤ Real.log (8 / δ) := by
  intro Bnd1 Bnd2
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hTR : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hlogT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by linarith)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogδ_pos : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr hδ1)
  have hln2_gt : (0.69 : ℝ) < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_bound (x := 0.69) (by norm_num) (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at this
    have := (abs_le.mp this).2; norm_num at this; linarith
  have hlogT_ge : (0.69 : ℝ) < Real.log (T : ℝ) := lt_of_lt_of_le hln2_gt (Real.log_le_log (by norm_num) hTR)
  have hlogN_ge : (0.69 : ℝ) < Real.log (N : ℝ) := lt_of_lt_of_le hln2_gt (Real.log_le_log (by norm_num) hNR)
  have hmin_eq_Bnd : min Bnd1 Bnd2 = (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
      Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) := by
    have hd32 : (d : ℝ) ^ ((3 : ℝ) / 2) = (d : ℝ) * Real.sqrt (d : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]; norm_num
    change min ((d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
      (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))))
      ((d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (N : ℝ)) *
      (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))) = _
    rw [hd32, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ T)]
    have hfac_nn : 0 ≤ (d : ℝ) * Real.sqrt (T : ℝ) *
        (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) := by positivity
    by_cases hcmp : Real.sqrt (d : ℝ) ≤ Real.sqrt (Real.log (N : ℝ))
    · rw [min_eq_left hcmp, min_eq_left (by have := mul_le_mul_of_nonneg_right hcmp hfac_nn; linarith)]
    · rw [min_eq_right (le_of_not_ge hcmp), min_eq_right (by have := mul_le_mul_of_nonneg_right (le_of_not_ge hcmp) hfac_nn; linarith)]; ring
  have hmin_ge_half : (1 / 2 : ℝ) ≤ min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) :=
    le_min (by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith)
      (by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith)
  have hBnd_min_ge : (1 / 2 : ℝ) ≤ min Bnd1 Bnd2 := by
    rw [hmin_eq_Bnd]
    have hsqT : (1.4 : ℝ) ≤ Real.sqrt (T : ℝ) := by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith
    have hfac : (0.69 : ℝ) ≤ Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)) := by
      linarith [Real.sqrt_nonneg (Real.log (T : ℝ) * Real.log (1 / δ))]
    have hmin8 : (0.8 : ℝ) ≤ min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) :=
      le_min (by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith)
        (by rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith)
    have hm1 : (0.8 : ℝ) ≤ (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) := by nlinarith
    have hm2 : (0.8 : ℝ) * 1.4 ≤ (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) * Real.sqrt (T : ℝ) := by nlinarith
    have hm3 : (0.8 : ℝ) * 1.4 * 0.69 ≤ (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) * Real.sqrt (T : ℝ) *
        (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) :=
      mul_le_mul hm2 hfac (by norm_num) (by positivity)
    linarith
  have hlog8_bound : Real.log (8 / δ) ≤ 5 * Real.log (T : ℝ) + Real.log (1 / δ) := by
    rw [show (8 / δ : ℝ) = (2 : ℝ) ^ (3 : ℕ) * (1 / δ) by ring,
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num) hTR]
  have hsqrt_Tlog8 : Real.sqrt ((T : ℝ) * Real.log (8 / δ)) ≤
      6 * Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) := by
    have h1 : Real.sqrt (Real.log (8 / δ)) ≤ 3 * Real.sqrt (Real.log (T : ℝ)) + Real.sqrt (Real.log (1 / δ)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt (Real.log (T : ℝ)) + Real.sqrt (Real.log (1 / δ)))]
      apply Real.sqrt_le_sqrt
      rw [add_sq, mul_pow, Real.sq_sqrt hlogT_pos.le, Real.sq_sqrt hlogδ_pos.le]
      nlinarith [Real.sqrt_nonneg (Real.log (T : ℝ)), Real.sqrt_nonneg (Real.log (1 / δ))]
    have h2 : Real.sqrt (Real.log (T : ℝ)) ≤ 2 * Real.log (T : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have h3 : Real.sqrt (Real.log (1 / δ)) ≤ 2 * Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)) := by
      rw [Real.sqrt_mul hlogT_pos.le]
      nlinarith [show (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (T : ℝ)) by
        rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith, Real.sqrt_nonneg (Real.log (1 / δ))]
    rw [Real.sqrt_mul (by positivity)]
    have hsum2 : Real.sqrt (Real.log (8 / δ)) ≤ 6 * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) := by
      linarith [hlogT_pos, Real.sqrt_nonneg (Real.log (T : ℝ) * Real.log (1 / δ))]
    calc Real.sqrt (T : ℝ) * Real.sqrt (Real.log (8 / δ))
        ≤ Real.sqrt (T : ℝ) * (6 * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))) :=
            mul_le_mul_of_nonneg_left hsum2 (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hsqrt8_le_min : Real.sqrt ((T : ℝ) * Real.log (8 / δ)) ≤ 12 * min Bnd1 Bnd2 := by
    rw [hmin_eq_Bnd]
    have hdm : (1 / 2 : ℝ) ≤ (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) := by
      calc (1 / 2 : ℝ) = 1 * (1 / 2) := by ring
        _ ≤ (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) :=
            mul_le_mul hdR hmin_ge_half (by norm_num) (by linarith)
    have htail_nn : 0 ≤ Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) := by positivity
    calc Real.sqrt ((T : ℝ) * Real.log (8 / δ))
        ≤ 6 * (Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))) := by linarith [hsqrt_Tlog8]
      _ = 12 * (1 / 2) * (Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))) := by ring
      _ ≤ 12 * ((d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ)))) *
            (Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))) :=
            mul_le_mul_of_nonneg_right (by linarith) htail_nn
      _ = _ := by ring
  have hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num) hNR]
  have hlog2N_ge : (1 : ℝ) < Real.log (2 * (N : ℝ)) := by
    rw [Real.log_mul (by norm_num) (by positivity)]; linarith
  have hlog4_le_8 : Real.log (4 / δ) ≤ Real.log (8 / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)
  exact ⟨hdR, hlogT_pos, hlogN_pos, hlogδ_pos, hmin_eq_Bnd, hmin_ge_half, hBnd_min_ge,
    hsqrt8_le_min, hlog2N_le, hlog2N_ge, hlog4_le_8⟩

private lemma claim1_Mt_dev_aux {d N T : ℕ} {R δ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P) (hN : 1 ≤ N) (branchD : Bool)
    (hv : (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) ∨ (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ T))
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∀ t, 1 ≤ t → t ≤ T → ∀ ω (i : Fin N),
      |tsTheta M t i ω - dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω)| ≤
        M.v t * claim1Mfn d N hN branchD (fun j => M.b t j ω, M.invSqrt t ω) (M.ζ t ω) * tsS M t i ω := by
  intro t ht1 htT ω i
  have hv_nn : 0 ≤ M.v t := by rcases hv with h | h <;> (rw [h t ht1 htT]; unfold tsV; positivity)
  have hrew : tsTheta M t i ω - dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) =
      M.v t * dotProduct ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) (M.ζ t ω) := by
    simp [tsTheta, tsMuTilde, dotProduct_add, dotProduct_smul, smul_eq_mul,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hwn : tsS M t i ω = symNorm (M.invSqrt t ω * (M.invSqrt t ω)ᵀ) (M.b t i ω) := by
    simp [tsS, M.hinvSqrt_sq t ht1 htT ω]
  have hwn2 : symNorm (M.invSqrt t ω * (M.invSqrt t ω)ᵀ) (M.b t i ω) =
      Real.sqrt (dotProduct ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω))) := by
    apply congr_arg Real.sqrt
    calc dotProduct (M.b t i ω) ((M.invSqrt t ω * (M.invSqrt t ω)ᵀ).mulVec (M.b t i ω))
        = dotProduct (M.b t i ω) ((M.invSqrt t ω).mulVec ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω))) := by
            rw [← Matrix.mulVec_mulVec]
      _ = dotProduct (Matrix.vecMul (M.b t i ω) (M.invSqrt t ω)) ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) :=
            Matrix.dotProduct_mulVec _ _ _
      _ = dotProduct ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) := by
            rw [(Matrix.mulVec_transpose (M.invSqrt t ω) (M.b t i ω)).symm]
  rw [hrew, abs_mul, abs_of_nonneg hv_nn, hwn]
  have hcore : |dotProduct ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) (M.ζ t ω)| ≤
      claim1Mfn d N hN branchD (fun j => M.b t j ω, M.invSqrt t ω) (M.ζ t ω) *
        symNorm (M.invSqrt t ω * (M.invSqrt t ω)ᵀ) (M.b t i ω) := by
    unfold claim1Mfn; split_ifs
    · rw [hwn2, mul_comm]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
        ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) (M.ζ t ω)
      have hnn1 : 0 ≤ dotProduct ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) :=
        Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hnn1]
      exact Real.sqrt_le_sqrt (by simpa [dotProduct, pow_two] using hcs)
    · have hle := Finset.le_sup' (fun j : Fin N =>
        if symNorm (M.invSqrt t ω * (M.invSqrt t ω)ᵀ) (M.b t j ω) = 0 then 0
        else |dotProduct ((M.invSqrt t ω)ᵀ.mulVec (M.b t j ω)) (M.ζ t ω)| /
          symNorm (M.invSqrt t ω * (M.invSqrt t ω)ᵀ) (M.b t j ω)) (Finset.mem_univ i)
      by_cases hs0 : symNorm (M.invSqrt t ω * (M.invSqrt t ω)ᵀ) (M.b t i ω) = 0
      · rw [hs0, mul_zero]
        have hzw : (M.invSqrt t ω)ᵀ.mulVec (M.b t i ω) = 0 := by
          rw [hwn2] at hs0
          have hsum0 : ∑ j : Fin d, ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω) j) *
              ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω) j) = 0 := by
            have := congr_arg (· ^ 2) hs0
            simpa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _), dotProduct] using this
          ext k; change ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω)) k = 0
          have := Finset.single_le_sum (fun j _ => mul_self_nonneg ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω) j)) (Finset.mem_univ k)
          nlinarith [mul_self_nonneg ((M.invSqrt t ω)ᵀ.mulVec (M.b t i ω) k)]
        simp [hzw]
      · have hspos : 0 < symNorm (M.invSqrt t ω * (M.invSqrt t ω)ᵀ) (M.b t i ω) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
        simp only [hs0, ite_false] at hle
        exact (div_le_iff₀ hspos).mp hle
  nlinarith


private lemma claim1_trunc_props {d N T t0 : ℕ} {R δ kConst : ℝ}
    {Ω α : Type} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P)
    (hR : 0 < R) (ht0_ge5 : 5 ≤ t0)
    (hv : (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) ∨ (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ T))
    (hk_pos : 0 < kConst)
    (Mfn : α → (Fin d → ℝ) → ℝ) (hMfn_nn : ∀ p z, 0 ≤ Mfn p z)
    (Xmat : ℕ → Ω → α) (Mt : ℕ → Ω → ℝ) (hMt_eq : ∀ t ω, Mt t ω = Mfn (Xmat t ω) (M.ζ t ω))
    (hMt_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F t] (Mt t))
    (hS_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsS M t i))
    (hΔ_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsDelta M t i))
    (EmuT : ℕ → Ω → Prop)
    (hEmuT_meas : ∀ t, 1 ≤ t → t ≤ T → MeasurableSet[M.F (t - 1)] {ω | EmuT t ω})
    (g0 : ℕ → ℝ) (hg0_eq : ∀ t, g0 t = kConst * M.v t + tsEllTilde d R δ t)
    (regP : ℕ → Ω → ℝ) (hregP_pos : ∀ t ω, EmuT t ω → regP t ω = tsRegret M t ω) (hregP_neg : ∀ t ω, ¬ EmuT t ω → regP t ω = 0)
    (uVar : ℕ → Ω → ℝ) (huVar_eq : ∀ t ω, uVar t ω = min 1 (g0 t * tsS M t (M.a t ω) ω))
    (wVar : ℕ → Ω → ℝ) (hwVar_eq : ∀ t ω, wVar t ω =
      min 1 ((kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω)) :
    (∀ t, 1 ≤ t → t ≤ T → ∀ i ω, 0 ≤ tsS M t i ω ∧ tsS M t i ω ≤ 1) ∧
    (∀ t, 1 ≤ t → t ≤ T → 0 ≤ M.v t) ∧
    (∀ t, 1 ≤ t → t ≤ T → 1 ≤ g0 t) ∧
    (∀ t, t0 ≤ t → t ≤ T → ∀ ω, 0 ≤ wVar t ω ∧ wVar t ω ≤ 1) ∧
    (∀ t, t0 ≤ t → t ≤ T → ∀ ω, uVar t ω ≤ wVar t ω) ∧
    (∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (wVar t)) ∧
    (∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (uVar t)) ∧
    (∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (regP t)) ∧
    (∀ t, t0 ≤ t → t ≤ T → ∀ ω, 0 ≤ regP t ω ∧ regP t ω ≤ 1) := by
  have hS_bd : ∀ t, 1 ≤ t → t ≤ T → ∀ i ω, 0 ≤ tsS M t i ω ∧ tsS M t i ω ≤ 1 := fun t ht1 htT i ω =>
    let hq := posDef_ge_one_inv_quadForm_le (designMat_posDef M.b M.a t ω) (designMat_quadForm_ge M.b M.a t ω) (M.b t i ω)
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (le_trans hq.2 (M.hb_norm t ht1 htT i ω))⟩
  have hv_nn : ∀ t, 1 ≤ t → t ≤ T → 0 ≤ M.v t := fun t ht1 htT => by
    rcases hv with h | h <;> (rw [h t ht1 htT]; unfold tsV; positivity)
  have hg0_ge1 : ∀ t, 1 ≤ t → t ≤ T → 1 ≤ g0 t := fun t ht1 htT => by
    rw [hg0_eq]; unfold tsEllTilde; linarith [mul_nonneg hk_pos.le (hv_nn t ht1 htT),
      mul_nonneg hR.le (Real.sqrt_nonneg ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (2 / δ)))]
  have hw_bd : ∀ t, t0 ≤ t → t ≤ T → ∀ ω, 0 ≤ wVar t ω ∧ wVar t ω ≤ 1 := fun t ht1 ht2 ω => by
    rw [hwVar_eq]
    refine ⟨le_min zero_le_one (mul_nonneg ?_ (hS_bd t (by omega) ht2 _ ω).1), min_le_left _ _⟩
    have := hv_nn t (by omega) ht2
    have : 0 ≤ Mt t ω := by rw [hMt_eq]; exact hMfn_nn _ _
    have : 0 ≤ tsEllTilde d R δ t := by
      unfold tsEllTilde; linarith [mul_nonneg hR.le (Real.sqrt_nonneg ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (2 / δ)))]
    nlinarith
  have hu_le_w : ∀ t, t0 ≤ t → t ≤ T → ∀ ω, uVar t ω ≤ wVar t ω := fun t ht1 ht2 ω => by
    rw [huVar_eq, hwVar_eq, hg0_eq]
    have hMnn : 0 ≤ Mt t ω := by rw [hMt_eq]; exact hMfn_nn _ _
    exact min_le_min_left 1 (mul_le_mul_of_nonneg_right
      (by nlinarith [hv_nn t (by omega) ht2]) (hS_bd t (by omega) ht2 _ ω).1)
  have hSa_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F t] (fun ω => tsS M t (M.a t ω) ω) := by
    intro t ht1 htT
    have hsum : (fun ω => tsS M t (M.a t ω) ω) =
        fun ω => ∑ i : Fin N, if M.a t ω = i then tsS M t i ω else 0 := by ext ω; simp
    rw [hsum]; refine Finset.measurable_sum _ fun i _ =>
      Measurable.ite (((M.ha_meas' t ht1 htT).mono (M.hFF' t ht1 htT).2 le_rfl) (measurableSet_singleton i))
        ((hS_meas t ht1 htT i).mono (M.F.mono (Nat.sub_le t 1)) le_rfl) measurable_const
  have hw_meas : ∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (wVar t) := fun t ht1 ht2 => by
    have : wVar t = fun ω => min 1 ((kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω) :=
      funext (hwVar_eq t)
    rw [this]
    exact (measurable_const.min (((measurable_const.add ((hMt_meas t (by omega) ht2).mul measurable_const)).add measurable_const).mul
      (hSa_meas t (by omega) ht2))).stronglyMeasurable
  have hu_meas : ∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (uVar t) := fun t ht1 ht2 => by
    have : uVar t = fun ω => min 1 (g0 t * tsS M t (M.a t ω) ω) := funext (huVar_eq t)
    rw [this]
    exact (measurable_const.min (measurable_const.mul (hSa_meas t (by omega) ht2))).stronglyMeasurable
  have hregP_meas : ∀ t, t0 ≤ t → t ≤ T → StronglyMeasurable[M.F t] (regP t) := by
    intro t ht1 ht2
    have hDa : Measurable[M.F t] (tsRegret M t) := by
      have hsum : tsRegret M t = fun ω => ∑ i : Fin N, if M.a t ω = i then tsDelta M t i ω else 0 := by
        ext ω; simp [tsRegret]
      rw [hsum]; refine Finset.measurable_sum _ fun i _ =>
        Measurable.ite (((M.ha_meas' t (by omega) ht2).mono (M.hFF' t (by omega) ht2).2 le_rfl) (measurableSet_singleton i))
          ((hΔ_meas t (by omega) ht2 i).mono (M.F.mono (Nat.sub_le t 1)) le_rfl) measurable_const
    classical
    have : regP t = fun ω => if EmuT t ω then tsRegret M t ω else 0 := by
      ext ω; by_cases hE : EmuT t ω
      · simp [hE, hregP_pos t ω hE]
      · simp [hE, hregP_neg t ω hE]
    rw [this]
    exact (Measurable.ite ((M.F.mono (Nat.sub_le t 1)) _ (hEmuT_meas t (by omega) ht2)) hDa measurable_const).stronglyMeasurable
  have hregP_bd : ∀ t, t0 ≤ t → t ≤ T → ∀ ω, 0 ≤ regP t ω ∧ regP t ω ≤ 1 := fun t ht1 ht2 ω => by
    by_cases hE : EmuT t ω
    · rw [hregP_pos t ω hE]
      exact ⟨sub_nonneg.mpr (M.haStar_max t (by omega) ht2 ω _), M.hΔ_le_one t (by omega) ht2 ω _⟩
    · rw [hregP_neg t ω hE]
      exact ⟨le_rfl, zero_le_one⟩
  exact ⟨hS_bd, hv_nn, hg0_ge1, hw_bd, hu_le_w, hw_meas, hu_meas, hregP_meas, hregP_bd⟩

private lemma claim1_good_assemble {d N T t0 : ℕ} {R δ C Brate kConst Bnd1 Bnd2 : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P)
    (hd : 1 ≤ d) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 2 ≤ T)
    (ht0_ge5 : 5 ≤ t0) (ht0_le_T : t0 ≤ T) (ht0_geR : Real.exp (1 / R ^ 2) ≤ (t0 : ℝ))
    (hC_eq : C = 2 * (t0 : ℝ) + 25000 * (R + 1)) (hC_pos : 0 < C)
    (hv : (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) ∨ (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ T))
    (hdR : (1 : ℝ) ≤ (d : ℝ)) (hlogT_pos : 0 < Real.log (T : ℝ)) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ))
    (hlogδ_pos : 0 < Real.log (1 / δ)) (hlog8_le_T : Real.log (8 / δ) ≤ (T : ℝ))
    (hlog4_le_8 : Real.log (4 / δ) ≤ Real.log (8 / δ))
    (hBrate_ge : (1 / 2 : ℝ) ≤ Brate) (branchD : Bool)
    (hbranchD_eq : branchD = decide ((d : ℝ) ≤ 4 * Real.log (2 * (N : ℝ))))
    (hBrate_eq : Brate = if branchD then (d : ℝ) / 2 else Real.log (2 * (N : ℝ)))
    (hk_pos : 0 < kConst) (hk_le_min : kConst ≤ 16 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))))
    (hmin_ge_half : (1 / 2 : ℝ) ≤ min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))))
    (hmin_eq_Bnd : min Bnd1 Bnd2 = (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
      Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))))
    (hBnd_half : (1 / 2 : ℝ) ≤ min Bnd1 Bnd2)
    (hsqrt8_le_min : Real.sqrt ((T : ℝ) * Real.log (8 / δ)) ≤ 12 * min Bnd1 Bnd2)
    (Mt : ℕ → Ω → ℝ) (hMt_nn : ∀ t ω, 0 ≤ Mt t ω)
    (EmuT : ℕ → Ω → Prop)
    (regP : ℕ → Ω → ℝ) (hregP_pos : ∀ t ω, EmuT t ω → regP t ω = tsRegret M t ω)
    (wVar : ℕ → Ω → ℝ) (hwVar_eq : ∀ t ω, wVar t ω =
      min 1 ((kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω))
    (G1 G2 G3 G4 : Set Ω)
    (hG1_eq : G1 = {ω | ∀ t, 1 ≤ t → t ≤ T → EmuT t ω})
    (hG2_eq : G2 = {ω | ∑ t ∈ Finset.Icc t0 T, (regP t ω - P[regP t | M.F (t - 1)] ω) ≥
      Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ))})
    (hG3_eq : G3 = {ω | ∑ t ∈ Finset.Icc t0 T, (P[wVar t | M.F (t - 1)] ω - 2 * wVar t ω) ≥ 2 * Real.log (8 / δ)})
    (hG4_eq : G4 = {ω | ∑ t ∈ Finset.Icc t0 T, (Mt t ω) ^ 2 ≥ 4 * (T : ℝ) * Brate + 4 * Real.log (8 / δ)})
    (hG1_compl : P.real G1ᶜ ≤ δ / 2)
    (hG2_prob : P.real G2 ≤ δ / 4)
    (hG3_prob : P.real G3 ≤ δ / 8)
    (hG4_prob : P.real G4 ≤ δ / 8)
    (hone_step : ∀ t, t0 ≤ t → t ≤ T →
      P[regP t | M.F (t - 1)] ≤ᵐ[P] fun ω => 76 * P[wVar t | M.F (t - 1)] ω) :
    P.real {ω | tsTotalRegret M T ω ≤ C * Bnd1 ∧ tsTotalRegret M T ω ≤ C * Bnd2} ≥ 1 - δ := by
  obtain ⟨Estep, hEstep_eq⟩ : ∃ S : Set Ω, S = {ω | ∀ t ∈ Finset.Icc t0 T, P[regP t | M.F (t - 1)] ω ≤ 76 * P[wVar t | M.F (t - 1)] ω} := ⟨_, rfl⟩
  have hall_one : ∀ᵐ ω ∂P, ∀ t ∈ Finset.Icc t0 T, P[regP t | M.F (t - 1)] ω ≤ 76 * P[wVar t | M.F (t - 1)] ω := by
    have hind : ∀ s : Finset ℕ, (∀ t ∈ s, t0 ≤ t ∧ t ≤ T) →
        ∀ᵐ ω ∂P, ∀ t ∈ s, P[regP t | M.F (t - 1)] ω ≤ 76 * P[wVar t | M.F (t - 1)] ω := fun s =>
      Finset.induction_on s (fun _ => Filter.Eventually.of_forall fun _ _ h => absurd h (Finset.notMem_empty _))
        fun a s _ ih hsub => by
          have ha := hone_step a (hsub a (Finset.mem_insert_self a s)).1 (hsub a (Finset.mem_insert_self a s)).2
          have hs := ih fun t ht => hsub t (Finset.mem_insert_of_mem ht)
          filter_upwards [ha, hs] with ω hωa hωs t ht
          rcases Finset.mem_insert.mp ht with rfl | hts
          · exact hωa
          · exact hωs t hts
    exact hind (Finset.Icc t0 T) fun t ht => Finset.mem_Icc.mp ht
  obtain ⟨Good, hGood_eq⟩ : ∃ S : Set Ω, S = G1 ∩ G2ᶜ ∩ G3ᶜ ∩ G4ᶜ ∩ Estep := ⟨_, rfl⟩
  have hGood_prob : P.real Good ≥ 1 - δ := by
    have hsub : Goodᶜ ⊆ G1ᶜ ∪ G2 ∪ G3 ∪ G4 ∪ Estepᶜ := by
      intro ω hω; rw [hGood_eq] at hω; by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      exact hω ⟨⟨⟨⟨hnot.1.1.1.1, hnot.1.1.1.2⟩, hnot.1.1.2⟩, hnot.1.2⟩, hnot.2⟩
    have hnull : P.real Estepᶜ = 0 := by
      rw [hEstep_eq]; unfold Measure.real
      have : ({ω | ∀ t ∈ Finset.Icc t0 T, P[regP t | M.F (t - 1)] ω ≤ 76 * P[wVar t | M.F (t - 1)] ω}ᶜ : Set Ω) =
          {ω | ¬ ∀ t ∈ Finset.Icc t0 T, P[regP t | M.F (t - 1)] ω ≤ 76 * P[wVar t | M.F (t - 1)] ω} := rfl
      rw [this, ae_iff.mp hall_one]; simp
    have hu1 : P.real (G1ᶜ ∪ G2) ≤ P.real G1ᶜ + P.real G2 := measureReal_union_le G1ᶜ G2
    have hu2 : P.real (G1ᶜ ∪ G2 ∪ G3) ≤ P.real (G1ᶜ ∪ G2) + P.real G3 := measureReal_union_le (G1ᶜ ∪ G2) G3
    have hu3 : P.real (G1ᶜ ∪ G2 ∪ G3 ∪ G4) ≤ P.real (G1ᶜ ∪ G2 ∪ G3) + P.real G4 := measureReal_union_le (G1ᶜ ∪ G2 ∪ G3) G4
    have hu4 : P.real (G1ᶜ ∪ G2 ∪ G3 ∪ G4 ∪ Estepᶜ) ≤ P.real (G1ᶜ ∪ G2 ∪ G3 ∪ G4) + P.real Estepᶜ :=
      measureReal_union_le (G1ᶜ ∪ G2 ∪ G3 ∪ G4) Estepᶜ
    have hm : P.real Goodᶜ ≤ P.real (G1ᶜ ∪ G2 ∪ G3 ∪ G4 ∪ Estepᶜ) := measureReal_mono hsub
    have hcompl : P.real Goodᶜ ≤ δ := by linarith only [hm, hu4, hu3, hu2, hu1, hnull, hG1_compl, hG2_prob, hG3_prob, hG4_prob]
    have h1 : 1 ≤ P.real Good + P.real Goodᶜ := by
      have hu := measureReal_union_le (μ := P) Good Goodᶜ
      rw [Set.union_compl_self, probReal_univ] at hu; exact hu
    linarith only [hcompl, h1]
  have hGood_sub : Good ⊆ {ω | tsTotalRegret M T ω ≤ C * Bnd1 ∧ tsTotalRegret M T ω ≤ C * Bnd2} := by
    intro ω hω; rw [hGood_eq] at hω
    rcases hω with ⟨⟨⟨⟨hG1, hG2⟩, hG3⟩, hG4⟩, hone⟩
    rw [hEstep_eq] at hone
    rw [hG1_eq] at hG1
    rw [hG2_eq] at hG2; rw [hG3_eq] at hG3; rw [hG4_eq] at hG4
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hG2 hG3 hG4
    have hsplit : tsTotalRegret M T ω = ∑ t ∈ Finset.Ico 1 t0, tsRegret M t ω + ∑ t ∈ Finset.Icc t0 T, regP t ω := by
      unfold tsTotalRegret
      have hU : Finset.Ico 1 t0 ∪ Finset.Icc t0 T = Finset.Icc 1 T := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [← hU, Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
        rw [Finset.mem_Ico] at h1; rw [Finset.mem_Icc] at h2; omega)]
      congr 1; exact Finset.sum_congr rfl fun t ht => by
        have htm := Finset.mem_Icc.mp ht; rw [hregP_pos t ω (hG1 t (by omega) htm.2)]
    have hhead : ∑ t ∈ Finset.Ico 1 t0, tsRegret M t ω ≤ (t0 : ℝ) := by
      calc _ ≤ ∑ _ ∈ Finset.Ico 1 t0, (1 : ℝ) := Finset.sum_le_sum fun t ht =>
              M.hΔ_le_one t (Finset.mem_Ico.mp ht).1 (by have := (Finset.mem_Ico.mp ht).2; omega) ω _
        _ = ((t0 - 1 : ℕ) : ℝ) := by simp [Nat.card_Ico]
        _ ≤ (t0 : ℝ) := by exact_mod_cast Nat.sub_le t0 1
    have hsum_reg : ∑ t ∈ Finset.Icc t0 T, regP t ω ≤
        Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ)) +
        152 * ∑ t ∈ Finset.Icc t0 T, wVar t ω + 152 * Real.log (8 / δ) := by
      rw [Finset.sum_sub_distrib] at hG2
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hG3
      have h1 : ∑ t ∈ Finset.Icc t0 T, P[regP t | M.F (t - 1)] ω ≤
          76 * ∑ t ∈ Finset.Icc t0 T, P[wVar t | M.F (t - 1)] ω := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hone
      linarith
    have hsum_w : ∑ t ∈ Finset.Icc t0 T, wVar t ω ≤ 156 * R * min Bnd1 Bnd2 :=
      claim1_wvar_sum_bound M hd hR hδ0 hδ1 hT ht0_ge5 ht0_le_T ht0_geR hv
        hdR hlogT_pos hlogN_pos hlog2N_le hlogδ_pos hlog8_le_T hBrate_ge branchD hbranchD_eq
        hBrate_eq hk_pos hk_le_min hmin_ge_half hmin_eq_Bnd Mt hMt_nn
        wVar hwVar_eq ω hG4
    have hlog8_nn : 0 ≤ Real.log (8 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    have hlog8_le_sqrt : Real.log (8 / δ) ≤ Real.sqrt ((T : ℝ) * Real.log (8 / δ)) := by
      rw [Real.le_sqrt hlog8_nn (mul_nonneg (Nat.cast_nonneg T) hlog8_nn)]
      nlinarith only [hlog8_le_T, hlog8_nn]
    have haz_le : Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ)) ≤ 24 * min Bnd1 Bnd2 := by
      have h1 : Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ)) ≤ 2 * Real.sqrt ((T : ℝ) * Real.log (8 / δ)) := by
        have hrew : (2 : ℝ) * Real.sqrt ((T : ℝ) * Real.log (8 / δ)) = Real.sqrt (4 * ((T : ℝ) * Real.log (8 / δ))) := by
          calc (2 : ℝ) * Real.sqrt ((T : ℝ) * Real.log (8 / δ))
              = Real.sqrt 4 * Real.sqrt ((T : ℝ) * Real.log (8 / δ)) := by norm_num
            _ = Real.sqrt (4 * ((T : ℝ) * Real.log (8 / δ))) := (Real.sqrt_mul (by norm_num) _).symm
        rw [hrew]; apply Real.sqrt_le_sqrt
        nlinarith only [hlog4_le_8, hlog8_nn, Nat.cast_nonneg (α := ℝ) T]
      linarith only [h1, hsqrt8_le_min]
    have hBnd_nn : 0 ≤ min Bnd1 Bnd2 := by
      linarith only [Real.sqrt_nonneg ((T : ℝ) * Real.log (8 / δ)), hsqrt8_le_min]

    have htot_C : tsTotalRegret M T ω ≤ C * min Bnd1 Bnd2 := by
      have ht0_bd : (t0 : ℝ) ≤ 2 * (t0 : ℝ) * min Bnd1 Bnd2 := by nlinarith only [hBnd_half, Nat.cast_nonneg (α := ℝ) t0]
      have hC_ge2 : 2 * (t0 : ℝ) + 24 + 152 * 156 * R + 152 * 12 ≤ C := by rw [hC_eq]; linarith
      have hlog_bd : Real.log (8 / δ) ≤ 12 * min Bnd1 Bnd2 := le_trans hlog8_le_sqrt hsqrt8_le_min
      have hreg_bd : ∑ t ∈ Finset.Icc t0 T, regP t ω ≤ (24 + 152 * 156 * R + 152 * 12) * min Bnd1 Bnd2 := by
        nlinarith only [hsum_reg, haz_le, hsum_w, hlog_bd]
      rw [hsplit]; nlinarith only [hhead, ht0_bd, hreg_bd, hC_ge2, hBnd_nn]
    exact ⟨le_trans htot_C (mul_le_mul_of_nonneg_left (min_le_left _ _) hC_pos.le),
      le_trans htot_C (mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le)⟩
  exact le_trans hGood_prob (measureReal_mono hGood_sub)


private lemma claim1_EmuT_meas_step {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {b : Ω → Fin d → ℝ} {muHat : Ω → Fin d → ℝ} {μ : Fin d → ℝ} {c : ℝ} {s : Ω → ℝ}
    (hb : Measurable b) (hmu : Measurable muHat) (hs : Measurable s) :
    MeasurableSet {ω | |dotProduct (b ω) (muHat ω) - dotProduct (b ω) μ| ≤ c * s ω} := by
  refine measurableSet_le ?_ (measurable_const.mul hs)
  have h1 : Measurable (fun ω => dotProduct (b ω) (muHat ω)) :=
    Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp hb).mul ((measurable_pi_apply j).comp hmu)
  have h2 : Measurable (fun ω => dotProduct (b ω) μ) :=
    Finset.measurable_sum Finset.univ fun j _ =>
      ((measurable_pi_apply j).comp hb).mul measurable_const
  exact (h1.sub h2).abs

private lemma claim1_EmuT_aux {d N T : ℕ} {R δ : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P)
    (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hmuHat_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (tsMuHat M.b M.r M.a t))
    (hS_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsS M t i))
    (EmuT : ℕ → Ω → Prop)
    (hEmuT_eq : ∀ t ω, EmuT t ω = ∀ i : Fin N,
      |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| ≤
        tsEllTilde d R δ t * tsS M t i ω)
    (G1 : Set Ω) (hG1_eq : G1 = {ω | ∀ t, 1 ≤ t → t ≤ T → EmuT t ω}) :
    (∀ t, 1 ≤ t → t ≤ T → MeasurableSet[M.F (t - 1)] {ω | EmuT t ω}) ∧
    P.real G1ᶜ ≤ δ / 2 := by
  have hEmuT_meas : ∀ t, 1 ≤ t → t ≤ T → MeasurableSet[M.F (t - 1)] {ω | EmuT t ω} := by
    intro t ht1 htT
    rw [show {ω | EmuT t ω} = ⋂ i : Fin N,
        {ω | |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| ≤
          tsEllTilde d R δ t * tsS M t i ω} by ext ω; simp [hEmuT_eq]]
    exact MeasurableSet.iInter fun i =>
      @claim1_EmuT_meas_step d Ω (M.F (t - 1)) (M.b t i) (tsMuHat M.b M.r M.a t) M.μ
        (tsEllTilde d R δ t) (tsS M t i) (M.hb_meas t ht1 htT i) (hmuHat_meas t ht1 htT) (hS_meas t ht1 htT i)
  have hG1_compl : P.real G1ᶜ ≤ δ / 2 := by
    have hset : G1ᶜ = {ω | ∃ t, 1 ≤ t ∧ t ≤ T ∧ ∃ i : Fin N,
        |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| >
          (R * Real.sqrt ((d : ℝ) * Real.log (t : ℝ) + 2 * Real.log (1 / (δ / 2))) + 1) * tsS M t i ω} := by
      ext ω; rw [hG1_eq]; simp only [hEmuT_eq, Set.mem_compl_iff, Set.mem_setOf_eq, not_forall, not_le,
        tsEllTilde, show 1 / (δ / 2) = 2 / δ by ring]
      exact ⟨fun ⟨t, ht1, ht2, i, hi⟩ => ⟨t, ht1, ht2, i, hi⟩,
             fun ⟨t, ht1, ht2, i, hi⟩ => ⟨t, ht1, ht2, i, hi⟩⟩
    rw [hset]; exact ayps_anytime_bound M hR (by linarith) (by linarith)
  exact ⟨hEmuT_meas, hG1_compl⟩


private lemma claim1_main_tail {d N T t0 : ℕ} {R δ C Brate kConst Bnd1 Bnd2 : ℝ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : LinearContextualTS d N T R δ Ω P)
    (hd : 1 ≤ d) (hN : 1 ≤ N) (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hT : 2 ≤ T)
    (ht0_ge5 : 5 ≤ t0) (ht0_le_T : t0 ≤ T) (ht0_geR : Real.exp (1 / R ^ 2) ≤ (t0 : ℝ))
    (hC_eq : C = 2 * (t0 : ℝ) + 25000 * (R + 1)) (hC_pos : 0 < C)
    (hv : (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ t) ∨ (∀ t, 1 ≤ t → t ≤ T → M.v t = tsV d R δ T))
    (hdR : (1 : ℝ) ≤ (d : ℝ)) (hlogT_pos : 0 < Real.log (T : ℝ)) (hlogN_pos : 0 < Real.log (N : ℝ))
    (hlog2N_le : Real.log (2 * (N : ℝ)) ≤ 2 * Real.log (N : ℝ))
    (hlogδ_pos : 0 < Real.log (1 / δ)) (hlog8_le_T : Real.log (8 / δ) ≤ (T : ℝ))
    (hlog4_le_8 : Real.log (4 / δ) ≤ Real.log (8 / δ))
    (hBrate_ge : (1 / 2 : ℝ) ≤ Brate) (branchD : Bool)
    (hbranchD_eq : branchD = decide ((d : ℝ) ≤ 4 * Real.log (2 * (N : ℝ))))
    (hBrate_eq : Brate = if branchD then (d : ℝ) / 2 else Real.log (2 * (N : ℝ)))
    (hk_pos : 0 < kConst) (hk_le_min : kConst ≤ 16 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))))
    (hmin_ge_half : (1 / 2 : ℝ) ≤ min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))))
    (hmin_eq_Bnd : min Bnd1 Bnd2 = (d : ℝ) * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) *
      Real.sqrt (T : ℝ) * (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))))
    (hBnd_min_ge : (1 / 2 : ℝ) ≤ min Bnd1 Bnd2)
    (hsqrt8_le_min : Real.sqrt ((T : ℝ) * Real.log (8 / δ)) ≤ 12 * min Bnd1 Bnd2)
    (Mfn : (Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ)
    (hMfn_eq : Mfn = claim1Mfn d N hN branchD)
    (hMfn_nn : ∀ p z, 0 ≤ Mfn p z) (hMfn_meas : Measurable (Function.uncurry Mfn))
    (hMfn_mgf : ∀ p, ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (Real.exp ((Mfn p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) ≤ 1)
    (hMfn_tail : ∀ p, (stdGaussVec d).real {z | Mfn p z > kConst} ≤ 1 / 64)
    (hMfn_int : ∀ p, Integrable (Mfn p) (stdGaussVec d))
    (hMfn_mean : ∀ p, ∫ z, Mfn p z ∂(stdGaussVec d) ≤ kConst / 2)
    (hmuHat_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (tsMuHat M.b M.r M.a t))
    (hS_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsS M t i))
    (hΔ_meas : ∀ t, 1 ≤ t → t ≤ T → ∀ i : Fin N, Measurable[M.F (t - 1)] (tsDelta M t i)) :
    P.real {ω | tsTotalRegret M T ω ≤ C * Bnd1 ∧ tsTotalRegret M T ω ≤ C * Bnd2} ≥ 1 - δ := by
  classical
  obtain ⟨Xmat, hXmat_eq⟩ : ∃ f : ℕ → Ω → (Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ,
      ∀ t ω, f t ω = (fun i => M.b t i ω, M.invSqrt t ω) :=
    ⟨fun t ω => (fun i => M.b t i ω, M.invSqrt t ω), fun _ _ => rfl⟩
  have hXmat_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F (t - 1)] (Xmat t) := fun t ht1 htT => by
    have : Xmat t = fun ω => (fun i => M.b t i ω, M.invSqrt t ω) := funext (hXmat_eq t)
    rw [this]
    exact (@measurable_pi_lambda Ω (Fin N) (fun _ => Fin d → ℝ) (M.F (t - 1)) _ _
      fun i => M.hb_meas t ht1 htT i).prodMk (M.hinvSqrt_meas t ht1 htT)
  obtain ⟨Mt, hMt_eq⟩ : ∃ f : ℕ → Ω → ℝ, ∀ t ω, f t ω = Mfn (Xmat t ω) (M.ζ t ω) :=
    ⟨fun t ω => Mfn (Xmat t ω) (M.ζ t ω), fun _ _ => rfl⟩
  have hMt_meas : ∀ t, 1 ≤ t → t ≤ T → Measurable[M.F t] (Mt t) := fun t ht1 htT => by
    have : Mt t = fun ω => Mfn (Xmat t ω) (M.ζ t ω) := funext (hMt_eq t)
    rw [this]
    exact hMfn_meas.comp (((hXmat_meas t ht1 htT).mono (M.F.mono (Nat.sub_le t 1)) le_rfl).prodMk (M.hζ_meas t ht1 htT))
  have hMt_dev : ∀ t, 1 ≤ t → t ≤ T → ∀ ω (i : Fin N),
      |tsTheta M t i ω - dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω)| ≤
        M.v t * Mt t ω * tsS M t i ω := fun t ht1 htT ω i => by
    rw [hMt_eq, hMfn_eq, hXmat_eq]
    exact claim1_Mt_dev_aux M hN branchD hv hR hδ0 hδ1 t ht1 htT ω i
  obtain ⟨EmuT, hEmuT_eq⟩ : ∃ f : ℕ → Ω → Prop, ∀ t ω, f t ω = ∀ i : Fin N,
      |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| ≤
        tsEllTilde d R δ t * tsS M t i ω :=
    ⟨fun t ω => ∀ i : Fin N,
      |dotProduct (M.b t i ω) (tsMuHat M.b M.r M.a t ω) - dotProduct (M.b t i ω) M.μ| ≤
        tsEllTilde d R δ t * tsS M t i ω, fun _ _ => rfl⟩
  obtain ⟨G1, hG1_eq⟩ : ∃ S : Set Ω, S = {ω | ∀ t, 1 ≤ t → t ≤ T → EmuT t ω} := ⟨_, rfl⟩
  obtain ⟨hEmuT_meas, hG1_compl⟩ := claim1_EmuT_aux M hR hδ0 hδ1 hmuHat_meas hS_meas EmuT hEmuT_eq G1 hG1_eq
  obtain ⟨G4, hG4_eq⟩ : ∃ S : Set Ω, S = {ω | ∑ t ∈ Finset.Icc t0 T, (Mt t ω) ^ 2 ≥ 4 * (T : ℝ) * Brate + 4 * Real.log (8 / δ)} := ⟨_, rfl⟩
  have hG4_prob : P.real G4 ≤ δ / 8 := by
    rw [hG4_eq]
    exact claim1_G4_bound M hδ0 (by omega) ht0_le_T (by linarith) Mfn hMfn_meas hMfn_mgf Xmat hXmat_meas Mt hMt_eq hMt_meas
  obtain ⟨g0, hg0_eq⟩ : ∃ f : ℕ → ℝ, ∀ t, f t = kConst * M.v t + tsEllTilde d R δ t :=
    ⟨fun t => kConst * M.v t + tsEllTilde d R δ t, fun _ => rfl⟩
  obtain ⟨regP, hregP_eq⟩ : ∃ f : ℕ → Ω → ℝ, ∀ t ω, f t ω = if EmuT t ω then tsRegret M t ω else 0 :=
    ⟨fun t ω => if EmuT t ω then tsRegret M t ω else 0, fun _ _ => rfl⟩
  obtain ⟨uVar, huVar_eq⟩ : ∃ f : ℕ → Ω → ℝ, ∀ t ω, f t ω = min 1 (g0 t * tsS M t (M.a t ω) ω) :=
    ⟨fun t ω => min 1 (g0 t * tsS M t (M.a t ω) ω), fun _ _ => rfl⟩
  obtain ⟨wVar, hwVar_eq⟩ : ∃ f : ℕ → Ω → ℝ, ∀ t ω, f t ω =
      min 1 ((kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω) :=
    ⟨fun t ω => min 1 ((kConst * M.v t + Mt t ω * M.v t + tsEllTilde d R δ t) * tsS M t (M.a t ω) ω), fun _ _ => rfl⟩
  have hregP_pos : ∀ t ω, EmuT t ω → regP t ω = tsRegret M t ω := fun t ω hE => by rw [hregP_eq, if_pos hE]
  have hregP_neg : ∀ t ω, ¬ EmuT t ω → regP t ω = 0 := fun t ω hE => by rw [hregP_eq, if_neg hE]
  obtain ⟨hS_bd, hv_nn, hg0_ge1, hw_bd, hu_le_w, hw_meas, hu_meas, hregP_meas, hregP_bd⟩ :=
    claim1_trunc_props M hR ht0_ge5 hv hk_pos Mfn hMfn_nn Xmat Mt hMt_eq hMt_meas
      hS_meas hΔ_meas EmuT hEmuT_meas g0 hg0_eq regP hregP_pos hregP_neg
      uVar huVar_eq wVar hwVar_eq
  have hone_step : ∀ t, t0 ≤ t → t ≤ T →
      P[regP t | M.F (t - 1)] ≤ᵐ[P] fun ω => 76 * P[wVar t | M.F (t - 1)] ω :=
    fun t ht1 ht2 => claim1_step_bound M hd hR hδ0 hδ1 ht0_ge5 ht0_geR hv hk_pos
      Mfn hMfn_nn hMfn_meas hMfn_tail hMfn_int hMfn_mean
      hS_meas hΔ_meas hmuHat_meas Xmat hXmat_meas Mt hMt_eq hMt_meas hMt_dev
      EmuT hEmuT_eq hEmuT_meas g0 hg0_eq regP hregP_eq
      uVar huVar_eq wVar hwVar_eq
      hS_bd hv_nn hg0_ge1 hw_bd hu_le_w hw_meas hu_meas hregP_meas hregP_bd t ht1 ht2
  obtain ⟨G2, hG2_eq⟩ : ∃ S : Set Ω, S = {ω | ∑ t ∈ Finset.Icc t0 T, (regP t ω - P[regP t | M.F (t - 1)] ω) ≥
      Real.sqrt (2 * (T : ℝ) * Real.log (4 / δ))} := ⟨_, rfl⟩
  have hG2_prob : P.real G2 ≤ δ / 4 := by
    rw [hG2_eq]; exact claim1_G2_bound M hδ0 hδ1 (by omega) ht0_le_T regP hregP_meas hregP_bd
  obtain ⟨G3, hG3_eq⟩ : ∃ S : Set Ω, S = {ω | ∑ t ∈ Finset.Icc t0 T, (P[wVar t | M.F (t - 1)] ω - 2 * wVar t ω) ≥ 2 * Real.log (8 / δ)} := ⟨_, rfl⟩
  have hG3_prob : P.real G3 ≤ δ / 8 := by
    rw [hG3_eq]
    have h := mult_chernoff_bound P M.F wVar t0 T (by omega) (Real.log (8 / δ))
      (Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))) hw_meas hw_bd
    rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h
  exact claim1_good_assemble M hd hR hδ0 hδ1 hT ht0_ge5 ht0_le_T ht0_geR hC_eq hC_pos hv
    hdR hlogT_pos hlogN_pos hlog2N_le hlogδ_pos hlog8_le_T hlog4_le_8 hBrate_ge branchD hbranchD_eq
    hBrate_eq hk_pos hk_le_min hmin_ge_half hmin_eq_Bnd hBnd_min_ge hsqrt8_le_min
    Mt (fun t ω => by rw [hMt_eq]; exact hMfn_nn _ _) EmuT regP hregP_pos wVar hwVar_eq
    G1 G2 G3 G4 hG1_eq hG2_eq hG3_eq hG4_eq hG1_compl hG2_prob hG3_prob hG4_prob hone_step

-- Sharp proof of claim_1 (Theorem 1, th:dep) with exact ln T exponent!
-- Uses M_t = ‖ζ_t‖_2 (when d ≤ 4 ln(2N)) or max_i |⟨w_i, ζ_t⟩| (otherwise),
-- eliminating E^θ(t) completely and bounding ∑ M_t^2 via exp(M_t^2/4 - Brate) supermartingale!
theorem prove_claim_1 : claim_1 := by
  intro R hR
  classical
  obtain ⟨t0, ht0_ge5, ht0_geR⟩ : ∃ n : ℕ, 5 ≤ n ∧ Real.exp (1 / R ^ 2) ≤ (n : ℝ) :=
    ⟨max 5 ⌈Real.exp (1 / R ^ 2)⌉₊, le_max_left _ _,
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 5 ⌈Real.exp (1 / R ^ 2)⌉₊))⟩
  obtain ⟨C, hC_eq⟩ : ∃ c : ℝ, c = 2 * (t0 : ℝ) + 25000 * (R + 1) := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  refine ⟨C, hC_pos, fun d N T hd hN hT δ hδ0 hδ1 Ω _ P _ M hv => ?_⟩
  -- Trivial case N = 1
  by_cases hN1 : N = 1
  · subst hN1
    have hreg0 : ∀ ω, tsTotalRegret M T ω = 0 := fun ω =>
      Finset.sum_eq_zero fun w _ => by
        simp only [tsRegret, tsDelta]; rw [Subsingleton.elim (M.a w ω) (M.aStar w ω), sub_self]
    have hset : {ω : Ω |
        tsTotalRegret M T ω ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) ∧
        tsTotalRegret M T ω ≤ C * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log ((1 : ℕ) : ℝ)) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))} = Set.univ := by
      ext ω; simp only [Set.mem_setOf_eq, hreg0 ω, Set.mem_univ, iff_true]
      have := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T) : (1 : ℝ) ≤ T)
      have := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
      exact ⟨by positivity, by simp⟩
    rw [hset, show P.real Set.univ = 1 by simp [Measure.real]]; linarith
  have hN2 : 2 ≤ N := by omega
  let Bnd1 : ℝ := (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
    (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))
  let Bnd2 : ℝ := (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (N : ℝ)) *
    (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))
  have htot_le_T : ∀ ω, tsTotalRegret M T ω ≤ (T : ℝ) := fun ω => by
    unfold tsTotalRegret tsRegret tsDelta
    calc _ ≤ ∑ _ ∈ Finset.Icc 1 T, (1 : ℝ) := Finset.sum_le_sum fun w hw =>
            M.hΔ_le_one w (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2 ω _
      _ = (T : ℝ) := by simp
  by_cases hT_small : T < t0
  · obtain ⟨_, _, _, _, _, _, hBnd_min_ge, _, _, _, _⟩ :=
      claim1_num_bounds (d := d) (N := N) (T := T) (δ := δ) hd hN2 hT hδ0 hδ1
    have hset : {ω : Ω |
        tsTotalRegret M T ω ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) ∧
        tsTotalRegret M T ω ≤ C * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (N : ℝ)) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))} = Set.univ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      have hT_le_C : (T : ℝ) ≤ C * min Bnd1 Bnd2 := by
        have hTt0 : (T : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast hT_small.le
        have h2t0 : 2 * (t0 : ℝ) ≤ C := by rw [hC_eq]; linarith
        nlinarith
      exact ⟨le_trans (htot_le_T ω) (le_trans hT_le_C (by simpa only [mul_assoc, Bnd1] using mul_le_mul_of_nonneg_left (min_le_left Bnd1 Bnd2) hC_pos.le)),
        le_trans (htot_le_T ω) (le_trans hT_le_C (by simpa only [mul_assoc, Bnd2] using mul_le_mul_of_nonneg_left (min_le_right Bnd1 Bnd2) hC_pos.le))⟩
    rw [hset, show P.real Set.univ = 1 by simp [Measure.real]]; linarith
  have ht0_le_T : t0 ≤ T := by omega
  obtain ⟨hdR, hlogT_pos, hlogN_pos, hlogδ_pos, hmin_eq_Bnd, hmin_ge_half, hBnd_min_ge,
      hsqrt8_le_min, hlog2N_le, hlog2N_ge, hlog4_le_8⟩ :=
    claim1_num_bounds hd hN2 hT hδ0 hδ1
  by_cases hδ_tiny : (T : ℝ) < Real.log (8 / δ)
  · have hT_le : (T : ℝ) ≤ C * min Bnd1 Bnd2 := by
      have hT_nn : (0 : ℝ) ≤ (T : ℝ) := by positivity
      have h1 : (T : ℝ) ≤ Real.sqrt ((T : ℝ) * Real.log (8 / δ)) := by
        rw [Real.le_sqrt hT_nn (mul_nonneg hT_nn (by linarith))]
        exact (sq (T : ℝ)).le.trans (mul_le_mul_of_nonneg_left hδ_tiny.le hT_nn)
      have hC12 : (12 : ℝ) ≤ C := by rw [hC_eq]; linarith
      exact le_trans h1 (le_trans hsqrt8_le_min (mul_le_mul_of_nonneg_right hC12 (by linarith)))
    have hset : {ω : Ω |
        tsTotalRegret M T ω ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) ∧
        tsTotalRegret M T ω ≤ C * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (N : ℝ)) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))} = Set.univ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨le_trans (htot_le_T ω) (le_trans hT_le (by simpa only [mul_assoc, Bnd1] using mul_le_mul_of_nonneg_left (min_le_left Bnd1 Bnd2) hC_pos.le)),
        le_trans (htot_le_T ω) (le_trans hT_le (by simpa only [mul_assoc, Bnd2] using mul_le_mul_of_nonneg_left (min_le_right Bnd1 Bnd2) hC_pos.le))⟩
    rw [hset, show P.real Set.univ = 1 by simp [Measure.real]]; linarith
  have hlog8_le_T : Real.log (8 / δ) ≤ (T : ℝ) := le_of_not_gt hδ_tiny
  -- Deterministic branch selection comparing d and 4 ln(2N)
  obtain ⟨branchD, hbranchD_eq⟩ : ∃ b : Bool, b = decide ((d : ℝ) ≤ 4 * Real.log (2 * (N : ℝ))) := ⟨_, rfl⟩
  obtain ⟨Brate, hBrate_eq⟩ : ∃ b : ℝ, b = if branchD then (d : ℝ) / 2 else Real.log (2 * (N : ℝ)) := ⟨_, rfl⟩
  obtain ⟨kConst, hkConst_eq⟩ : ∃ k : ℝ, k = 8 * Real.sqrt Brate := ⟨_, rfl⟩
  have hBrate_ge : (1 / 2 : ℝ) ≤ Brate := by
    rw [hBrate_eq]; split_ifs <;> linarith
  have hk_sq : kConst ^ 2 / 4 = 16 * Brate := by
    rw [hkConst_eq, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ Brate)]; ring
  have hk_pos : 0 < kConst := by
    rw [hkConst_eq]; exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  have hk_le_min : kConst ≤ 16 * min (Real.sqrt (d : ℝ)) (Real.sqrt (Real.log (N : ℝ))) :=
    claim1_hk_le_min hdR hlogN_pos hlog2N_le hlog2N_ge hbranchD_eq hBrate_eq hkConst_eq
  -- Define random deviation Mfn via extracted lemma (keeps heartbeat budget clean)
  obtain ⟨Mfn, hMfn_eq, hMfn_nn, hMfn_meas, hMfn_mgf⟩ :
      ∃ f : (Fin N → Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ → (Fin d → ℝ) → ℝ,
        f = claim1Mfn d N hN branchD ∧
        (∀ p z, 0 ≤ f p z) ∧ Measurable (Function.uncurry f) ∧
        (∀ p, ∫⁻ z : Fin d → ℝ, ENNReal.ofReal (Real.exp ((f p z) ^ 2 / 4 - Brate)) ∂(stdGaussVec d) ≤ 1) :=
    let h := claim1_Mfn_core d N hN branchD Brate kConst hBrate_ge hBrate_eq hk_sq hk_pos
    ⟨claim1Mfn d N hN branchD, rfl, h.1, h.2.1, h.2.2⟩
  obtain ⟨hMfn_tail, hMfn_int, hMfn_mean⟩ :=
    claim1_Mfn_tail_mean d N Mfn Brate kConst hBrate_ge hk_sq hk_pos hMfn_nn hMfn_meas hMfn_mgf
  obtain ⟨_, _, _, hmuHat_meas, hS_meas, hΔ_meas⟩ := claim1_meas_helpers M
  have hmain := claim1_main_tail M hd hN hR hδ0 hδ1 hT ht0_ge5 ht0_le_T ht0_geR hC_eq hC_pos hv
    hdR hlogT_pos hlogN_pos hlog2N_le hlogδ_pos hlog8_le_T hlog4_le_8 hBrate_ge branchD hbranchD_eq
    hBrate_eq hk_pos hk_le_min hmin_ge_half hmin_eq_Bnd hBnd_min_ge hsqrt8_le_min
    Mfn hMfn_eq hMfn_nn hMfn_meas hMfn_mgf hMfn_tail hMfn_int hMfn_mean
    hmuHat_meas hS_meas hΔ_meas
  have hset_eq : {ω : Ω | tsTotalRegret M T ω ≤ C * Bnd1 ∧ tsTotalRegret M T ω ≤ C * Bnd2} =
      {ω : Ω |
        tsTotalRegret M T ω ≤ C * (d : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (T : ℝ) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ))) ∧
        tsTotalRegret M T ω ≤ C * (d : ℝ) * Real.sqrt ((T : ℝ) * Real.log (N : ℝ)) *
          (Real.log (T : ℝ) + Real.sqrt (Real.log (T : ℝ) * Real.log (1 / δ)))} := by
    ext ω; simp only [Set.mem_setOf_eq, Bnd1, Bnd2, mul_assoc]
  rwa [hset_eq] at hmain

end Audit.A8192
