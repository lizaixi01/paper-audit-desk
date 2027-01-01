import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11488

open scoped BigOperators Matrix NNReal
open MeasureTheory ProbabilityTheory

def l1 {N : ℕ} (f : Fin N → ℝ) : ℝ :=
  ∑ t, |f t|

def l2Sq {N : ℕ} (f : Fin N → ℝ) : ℝ :=
  ∑ t, (f t) ^ 2

noncomputable def l2 {N : ℕ} (f : Fin N → ℝ) : ℝ :=
  Real.sqrt (l2Sq f)

noncomputable def l2On {N : ℕ} (E : Finset (Fin N)) (f : Fin N → ℝ) : ℝ :=
  Real.sqrt (∑ t ∈ E, (f t) ^ 2)

noncomputable def l2SqC {N : ℕ} (f : Fin N → ℂ) : ℝ :=
  ∑ t, ‖f t‖ ^ 2

noncomputable def l2C {N : ℕ} (f : Fin N → ℂ) : ℝ :=
  Real.sqrt (l2SqC f)

noncomputable def l2OnC {N : ℕ} (E : Finset (Fin N)) (f : Fin N → ℂ) : ℝ :=
  Real.sqrt (∑ t ∈ E, ‖f t‖ ^ 2)

noncomputable def linfC {N : ℕ} (f : Fin N → ℂ) : ℝ :=
  ((Finset.univ.sup fun k : Fin N => ‖f k‖₊ : ℝ≥0) : ℝ)

noncomputable def sortedAbs {N : ℕ} (f : Fin N → ℝ) (k : Fin N) : ℝ :=
  |f (Tuple.sort (fun t : Fin N => -|f t|) k)|

def InWeakLp {N : ℕ} (p R : ℝ) (f : Fin N → ℝ) : Prop :=
  ∀ k : Fin N, sortedAbs f k ≤ R * ((k.val + 1 : ℕ) : ℝ) ^ (-(1 / p))

def SignalBound {N : ℕ} (p R : ℝ) (f : Fin N → ℝ) : Prop :=
  if p < 1 then InWeakLp p R f else l1 f ≤ R

def IsMinimizer {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    (f g : Fin N → ℝ) : Prop :=
  F *ᵥ g = F *ᵥ f ∧ ∀ u, F *ᵥ u = F *ᵥ f → l1 g ≤ l1 u

def IsMinimizerRect {K N : ℕ} (F : Matrix (Fin K) (Fin N) ℝ)
    (f g : Fin N → ℝ) : Prop :=
  F *ᵥ g = F *ᵥ f ∧ ∀ u, F *ᵥ u = F *ᵥ f → l1 g ≤ l1 u

def HighProbability {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (ε : ℝ) (P : Ω → Prop) : Prop :=
  ∃ G : Set Ω, MeasurableSet G ∧ 1 - ε ≤ (μ G).toReal ∧ ∀ ω ∈ G, P ω

noncomputable def expectedRows {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (rows : (N : ℕ) → Ω → Finset (Fin N)) (N : ℕ) : ℝ :=
  ∫ ω, ((rows N ω).card : ℝ) ∂μ

def HoldsUUPAt {N : ℕ} (a b : ℝ) (F : Matrix (Fin N) (Fin N) ℝ)
    (K α lam : ℝ) : Prop :=
  ∀ (T : Finset (Fin N)) (f : Fin N → ℝ),
    (T.card : ℝ) ≤ α * K / lam →
    (∀ t, t ∉ T → f t = 0) →
    a * (K / (N : ℝ)) * l2Sq f ≤ l2Sq (F *ᵥ f) ∧
    l2Sq (F *ᵥ f) ≤ b * (K / (N : ℝ)) * l2Sq f

def HoldsUUPAtRect {K N : ℕ} (a b : ℝ) (F : Matrix (Fin K) (Fin N) ℝ)
    (α lam : ℝ) : Prop :=
  ∀ (T : Finset (Fin N)) (f : Fin N → ℝ),
    (T.card : ℝ) ≤ α * (K : ℝ) / lam →
    (∀ t, t ∉ T → f t = 0) →
    a * ((K : ℝ) / (N : ℝ)) * l2Sq f ≤ l2Sq (F *ᵥ f) ∧
    l2Sq (F *ᵥ f) ≤ b * ((K : ℝ) / (N : ℝ)) * l2Sq f

def HoldsUUPAtC {N : ℕ} (a b : ℝ) (F : Matrix (Fin N) (Fin N) ℂ)
    (K α lam : ℝ) : Prop :=
  ∀ (T : Finset (Fin N)) (f : Fin N → ℂ),
    (T.card : ℝ) ≤ α * K / lam →
    (∀ t, t ∉ T → f t = 0) →
    a * (K / (N : ℝ)) * l2SqC f ≤ l2SqC (F *ᵥ f) ∧
    l2SqC (F *ᵥ f) ≤ b * (K / (N : ℝ)) * l2SqC f

def UUP {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ) (K lam : ℕ → ℝ) : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        HighProbability μ (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => HoldsUUPAt (1 / 2) (3 / 2) (F N ω) (K N) α (lam N))

def UUPC {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℂ) (K lam : ℕ → ℝ) : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N →
        HighProbability μ (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => HoldsUUPAtC (1 / 2) (3 / 2) (F N ω) (K N) α (lam N))

def Certificate {N : ℕ} (F : Matrix (Fin N) (Fin N) ℝ)
    (T : Finset (Fin N)) (σ : Fin N → ℝ) : Prop :=
  ∃ V : Fin N → ℝ,
    (∀ t ∈ T, (Fᵀ *ᵥ V) t = σ t) ∧
    (∀ t, t ∉ T → |(Fᵀ *ᵥ V) t| ≤ 1 / 2)

def CertificateRect {K N : ℕ} (F : Matrix (Fin K) (Fin N) ℝ)
    (T : Finset (Fin N)) (σ : Fin N → ℝ) : Prop :=
  ∃ V : Fin K → ℝ,
    (∀ t ∈ T, (Fᵀ *ᵥ V) t = σ t) ∧
    (∀ t, t ∉ T → |(Fᵀ *ᵥ V) t| ≤ 1 / 2)

def CertificateC {N : ℕ} (F : Matrix (Fin N) (Fin N) ℂ)
    (T : Finset (Fin N)) (σ : Fin N → ℂ) : Prop :=
  ∃ V : Fin N → ℂ,
    (∀ t ∈ T, (Fᴴ *ᵥ V) t = σ t) ∧
    (∀ t, t ∉ T → ‖(Fᴴ *ᵥ V) t‖ ≤ 1 / 2)

def ERP {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ) (K lam : ℕ → ℝ) : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 2 ≤ N → ∀ T : Finset (Fin N),
      (T.card : ℝ) ≤ α * K N / lam N →
      ∀ σ : Fin N → ℝ, (∀ t ∈ T, |σ t| = 1) →
      HighProbability μ (C * (N : ℝ) ^ (-ρ / α))
        (fun ω => Certificate (F N ω) T σ)

def orthRows {K N : ℕ} (hKN : K ≤ N)
    (U : Matrix.orthogonalGroup (Fin N) ℝ) : Matrix (Fin K) (Fin N) ℝ :=
  fun k t => U.1 ⟨k.val, Nat.lt_of_lt_of_le k.isLt hKN⟩ t

noncomputable def gaussianMatrixMeasure (K N : ℕ) :
    Measure (Fin K × Fin N → ℝ) :=
  Measure.pi fun _ : Fin K × Fin N => gaussianReal 0 1

noncomputable def gaussianMatrix {K N : ℕ}
    (ω : Fin K × Fin N → ℝ) : Matrix (Fin K) (Fin N) ℝ :=
  fun k t => ω (k, t) / Real.sqrt (N : ℝ)

noncomputable def symBernoulliMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

noncomputable def binaryMatrixMeasure (K N : ℕ) :
    Measure (Fin K × Fin N → Bool) :=
  Measure.pi fun _ : Fin K × Fin N => symBernoulliMeasure

noncomputable def binaryMatrix {K N : ℕ}
    (ω : Fin K × Fin N → Bool) : Matrix (Fin K) (Fin N) ℝ :=
  fun k t => (if ω (k, t) then (1 : ℝ) else -1) / Real.sqrt (N : ℝ)

noncomputable def fourierSampleMeasure (N : ℕ) (τ : ℝ)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) : Measure (Fin N → Bool) :=
  Measure.pi fun _ : Fin N =>
    bernoulliMeasure true false ⟨τ, hτ0, hτ1⟩

noncomputable def fourierMatrix {N : ℕ} (ω : Fin N → Bool) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun k t =>
    if ω k then
      Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ)) /
        (Real.sqrt (N : ℝ) : ℂ)
    else 0

noncomputable def dft {N : ℕ} (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  (1 / (Real.sqrt (N : ℝ) : ℂ)) *
    ∑ t : Fin N, f t * Complex.exp (-2 * Real.pi * Complex.I * (k.val : ℂ) * (t.val : ℂ) / (N : ℂ))

noncomputable def xNorm {N : ℕ} (f : Fin N → ℂ) : ℝ :=
  Real.sqrt (N : ℝ) * ((Finset.univ.sup fun k : Fin N => ‖dft f k‖₊ : ℝ≥0) : ℝ)

def Um (N m : ℕ) : Set (Fin N → ℂ) :=
  {f | l2C f ≤ 1 ∧ (Finset.univ.filter fun t => f t ≠ 0).card ≤ m}

noncomputable def coveringNumber {E : Type*} (normE : E → ℝ) (subE : E → E → E)
    (U : Set E) (r : ℝ) : ℕ :=
  sInf {n : ℕ | ∃ s : Finset E, s.card = n ∧ ∀ x ∈ U, ∃ c ∈ s, normE (subE x c) < r}

noncomputable def kolmogorovEntropy {E : Type*} (normE : E → ℝ) (subE : E → E → E)
    (U : Set E) (r : ℝ) : ℝ :=
  Real.log (coveringNumber normE subE U r : ℝ) / Real.log 2

noncomputable def submatrixCols {K N : ℕ} (F : Matrix (Fin K) (Fin N) ℝ)
    (T : Finset (Fin N)) : Matrix (Fin K) T ℝ :=
  fun k t => F k t.1

noncomputable def l2DualV {K N : ℕ} (F : Matrix (Fin K) (Fin N) ℝ)
    (T : Finset (Fin N)) (σ : Fin N → ℝ) : Fin K → ℝ :=
  let FT := submatrixCols F T
  FT *ᵥ ((FTᵀ * FT)⁻¹ *ᵥ fun t : T => σ t.1)

noncomputable def gaussianPcComp {K N : ℕ} (T : Finset (Fin N))
    (ω : Fin K × Fin N → ℝ) (σ : Fin N → ℝ) (t : Fin N) : ℝ :=
  let F := gaussianMatrix ω
  ((Fᵀ *ᵥ l2DualV F T σ) t)

-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 so that log N > 0 and K / log N is
-- well-defined without hitting the division-by-zero default when N = 1.
-- Uniform random K orthonormal vectors in R^N are represented by the first K rows
-- of a Haar-distributed orthogonal matrix in O(N).
/-- Theorem 1.1 (lp-control): Optimal recovery of weak-l_p signals from K random orthonormal measurements. -/
def claim_1 : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C_prob : ℝ, 0 < C_prob ∧
      ∀ p : ℝ, 0 < p → p ≤ 1 →
      ∃ C_est : ℝ, 0 < C_est ∧
        ∀ (N K : ℕ), 2 ≤ N → 1 ≤ K → ∀ (hKN : K ≤ N)
          (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ))
          [IsProbabilityMeasure μ] [Measure.IsHaarMeasure μ]
          (R : ℝ), 0 ≤ R →
          ∀ f : Fin N → ℝ, SignalBound p R f →
            (μ {U | ¬ ∃! g, IsMinimizerRect (orthRows hKN U) f g} = 0) ∧
            HighProbability μ (C_prob * (N : ℝ) ^ (-ρ / α))
              (fun U => ∀ g, IsMinimizerRect (orthRows hKN U) f g →
                l2 (f - g) ≤ C_est * R * ((K : ℝ) / Real.log (N : ℝ)) ^ (-(1 / p - 1 / 2)))

-- [REPAIR] REPRESENTATION: A random row subset is represented by an N-by-N matrix
-- with unsampled rows zeroed, preserving measurements, row span, and l1 minimizers;
-- K := expectedRows mu rows is the real-valued expected row count E(|Omega|).
-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 and positive oversampling factors lam1, lam2
-- so that N^(-rho/alpha) and K / max(lam1, lam2) are well-defined without junk values.
/-- Theorem 1.2 (general-lp-control): Near-optimal l_2 recovery under abstract UUP and ERP. -/
def claim_2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ)
    (rows : (N : ℕ) → Ω → Finset (Fin N)) (lam₁ lam₂ : ℕ → ℝ),
    (∀ N, Measurable (fun ω => ((rows N ω).card : ℝ))) →
    (∀ N, 2 ≤ N → ∀ ω, (rows N ω).Nonempty) →
    (∀ N ω i, i ∉ rows N ω → ∀ j, F N ω i j = 0) →
    (∀ N, 2 ≤ N → 0 < lam₁ N ∧ 0 < lam₂ N) →
    (∀ N, 2 ≤ N → max (lam₁ N) (lam₂ N) ≤ expectedRows μ rows N) →
    UUP μ F (expectedRows μ rows) lam₁ →
    ERP μ F (expectedRows μ rows) lam₂ →
    ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
      ∀ α : ℝ, 0 < α → α ≤ α₀ →
      ∃ C_prob : ℝ, 0 < C_prob ∧
        ∀ p : ℝ, 0 < p → p ≤ 1 →
        ∃ C_est : ℝ, 0 < C_est ∧
          ∀ N : ℕ, 2 ≤ N → ∀ R : ℝ, 0 ≤ R →
          ∀ f : Fin N → ℝ, SignalBound p R f →
            HighProbability μ (C_prob * (N : ℝ) ^ (-ρ / α))
              (fun ω => ∀ g, IsMinimizer (F N ω) f g →
                l2 (f - g) ≤ C_est * R *
                  ((expectedRows μ rows N / max (lam₁ N) (lam₂ N)) ^ (-(1 / p - 1 / 2))))

-- [REPAIR] TYPO_FIX: Displays (2.2)-(2.3) in the paper omit the radius factor R from
-- equation (weak) (|theta|_(n) <= R * n^(-1/p)), implicitly setting R = 1 or dropping R.
-- We retain R explicitly on the RHS so the inequality is scale-homogeneous for all R >= 0
-- and reduces identically to the printed bound when R = 1.
-- [REPAIR] CONSERVATIVE_GENERALIZATION: SignalBound covers both the paper's 0 < p < 1
-- weak-l_p decay assumption (eq:weak) and the p = 1 l_1-ball case ||f||_1 <= R used in
-- Theorem 1.2 / Section 3.2.
-- [REPAIR] REPRESENTATION: Signals f and measurement matrices F are modeled over R
-- (matching f in R^N in Theorems 1.1-1.2 and Section 2, using F transpose); unsampled rows
-- of F N omega are zeroed in an N-by-N matrix, preserving measurements and l_1 minimizers;
-- K := expectedRows mu rows is E(|Omega|).
-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2, positive oversampling factor lam, and
-- nonempty top-entry set T so that |T|^(-1/p) and N^(-rho/alpha) avoid zero-base traps.
/-- Corollary 2.2 (teo:linfty-stability): High-probability entrywise decay bound for sorted magnitudes of fsharp. -/
def claim_3 : Prop :=
  ∀ p : ℝ, 0 < p → p ≤ 1 →
  ∃ C_p : ℝ, 0 < C_p ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℝ)
      (rows : (N : ℕ) → Ω → Finset (Fin N)) (lam : ℕ → ℝ),
      (∀ N, Measurable (fun ω => ((rows N ω).card : ℝ))) →
      (∀ N ω i, i ∉ rows N ω → ∀ j, F N ω i j = 0) →
      (∀ N, 2 ≤ N → 0 < lam N) →
      ERP μ F (expectedRows μ rows) lam →
      ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
        ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ C_prob : ℝ, 0 < C_prob ∧
          ∀ N : ℕ, 2 ≤ N → ∀ T : Finset (Fin N),
          0 < T.card →
          (T.card : ℝ) ≤ α * expectedRows μ rows N / lam N →
          ∀ R : ℝ, 0 ≤ R → ∀ f : Fin N → ℝ,
          SignalBound p R f →
          (∀ t ∈ T, ∀ u, u ∉ T → |f u| ≤ |f t|) →
            HighProbability μ (C_prob * (N : ℝ) ^ (-ρ / α))
              (fun ω => ∀ g, IsMinimizer (F N ω) f g →
                ∀ m : Fin N, 2 * T.card < m.val + 1 →
                  sortedAbs g m ≤ C_p * R * ((T.card : ℝ) ^ (-(1 / p))))

-- [REPAIR] TYPO_FIX: The printed statement of Corollary 3.1 refers to T obeying
-- equation (eq:uup), which is a cross-reference typo for the cardinality bound (eq:TK)
-- |T| <= alpha * K / lam, as confirmed by Definition UUP and the proof of Corollary 3.1.
-- [REPAIR] REPRESENTATION: Unsampled rows of F N omega are zeroed in an N-by-N complex matrix
-- (preserving the adjoint column space of F_Omega^* and l2 norms while covering both real
-- Gaussian/binary ensembles and the complex sampled Fourier ensemble). Only expectedRows > 0
-- is required (not pointwise nonemptiness of rows), allowing Bernoulli row sampling; N >= 2
-- and lam N > 0 avoid division-by-zero junk values.
/-- Corollary 3.1 (choose): High-probability extension theorem under UUP. -/
def claim_4 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : (N : ℕ) → Ω → Matrix (Fin N) (Fin N) ℂ)
      (rows : (N : ℕ) → Ω → Finset (Fin N)) (lam : ℕ → ℝ),
      (∀ N, Measurable (fun ω => ((rows N ω).card : ℝ))) →
      (∀ N ω i, i ∉ rows N ω → ∀ j, F N ω i j = 0) →
      (∀ N, 2 ≤ N → 0 < expectedRows μ rows N ∧ 0 < lam N) →
      UUPC μ F (expectedRows μ rows) lam →
      ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
        ∀ α : ℝ, 0 < α → α ≤ α₀ →
        ∃ C_prob : ℝ, 0 < C_prob ∧
          ∀ N : ℕ, 2 ≤ N →
            HighProbability μ (C_prob * (N : ℝ) ^ (-ρ / α))
              (fun ω => ∀ T : Finset (Fin N),
                (T.card : ℝ) ≤ α * expectedRows μ rows N / lam N →
                ∀ f : Fin N → ℂ,
                  ∃ V : Fin N → ℂ,
                    (∀ t ∈ T, ((F N ω)ᴴ *ᵥ V) t = f t) ∧
                    ∀ E : Finset (Fin N),
                      l2OnC E ((F N ω)ᴴ *ᵥ V) ≤
                        C * Real.sqrt (1 + (E.card : ℝ) / (α * expectedRows μ rows N / lam N)) *
                          l2OnC T f)

-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 so that log N > 0 and N^(-rho/alpha)
-- is well-defined; 1 <= K <= N follows Section 1.4.
/-- Lemma 4.1 (teo:GaussUUP): The Gaussian ensemble obeys UUP with oversampling factor log N. -/
def claim_5 : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N K : ℕ), 2 ≤ N → 1 ≤ K → K ≤ N →
        HighProbability (gaussianMatrixMeasure K N) (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => HoldsUUPAtRect (1 / 2) (3 / 2) (gaussianMatrix ω) α (Real.log (N : ℝ)))

-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 so that log N > 0. Per the paragraph
-- immediately preceding Lemma 4.2 (L1558-1561), the lower singular value constant 1/2
-- in UUP is replaced by an absolute positive constant c1 > 0 for the binary ensemble.
/-- Lemma 4.2 (teo:binaryUUP): The binary ensemble obeys UUP with oversampling factor log N. -/
def claim_6 : Prop :=
  ∃ c₁ α₀ ρ : ℝ, 0 < c₁ ∧ 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N K : ℕ), 2 ≤ N → 1 ≤ K → K ≤ N →
        HighProbability (binaryMatrixMeasure K N) (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => HoldsUUPAtRect c₁ (3 / 2) (binaryMatrix ω) α (Real.log (N : ℝ)))

-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 so that (log N)^6 > 0; tau in (0, 1)
-- is the Bernoulli row-sampling probability with expected row count K = tau * N.
/-- Lemma 4.3 (teo:FourierUUP): The Fourier ensemble obeys UUP with oversampling factor (log N)^6. -/
def claim_7 : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1), 2 ≤ N →
        HighProbability (fourierSampleMeasure N τ hτ0.le hτ1.le) (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => HoldsUUPAtC (1 / 2) (3 / 2) (fourierMatrix ω)
            (τ * (N : ℝ)) α ((Real.log (N : ℝ)) ^ 6))

-- [REPAIR] CONDITIONING_REPRESENTATION: Because F_{Omega T^c} and V are independent,
-- conditioning on V fixes V : Fin K -> R while keeping the entries of F_{Omega T^c}
-- i.i.d. N(0, 1/N). Require N > 0 so dividing by N avoids division-by-zero defaults.
/-- Proposition 6.1 (teo:simple): Conditional on V, components of P^c for the Gaussian ensemble are i.i.d. N(0, ||V||_2^2 / N). -/
def claim_8 : Prop :=
  ∀ (N K : ℕ) (T : Finset (Fin N)) (V : Fin K → ℝ), 0 < N →
    let μ : Measure (Fin K × {t : Fin N // t ∉ T} → ℝ) :=
      Measure.pi fun _ => gaussianReal 0 1
    let Pc : (Fin K × {t : Fin N // t ∉ T} → ℝ) → {t : Fin N // t ∉ T} → ℝ :=
      fun ω t => (1 / Real.sqrt (N : ℝ)) * ∑ k : Fin K, ω (k, t) * V k
    iIndepFun (fun t ω => Pc ω t) μ ∧
    ∀ t : {t : Fin N // t ∉ T},
      Measure.map (fun ω => Pc ω t) μ =
        gaussianReal 0 ⟨l2Sq V / (N : ℝ),
          div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)⟩

-- [REPAIR] TYPO_FIX: In L1735 the paper writes V := (F_{Omega T}^* F_{Omega T})^{-1} R_T sigma,
-- omitting the leading F_{Omega T} present in L1727 and in the proof L1769; we use the
-- dimensionally consistent V := F_{Omega T} (F_{Omega T}^* F_{Omega T})^{-1} R_T sigma.
-- [REPAIR] NON_DEGENERACY: Require N >= 2, 1 <= K <= N, T nonempty, and lam >= 0 so that
-- log N > 0 and sqrt(K / (6 |T|)) avoid division by zero.
/-- Lemma 6.2: Tail bound for P^c(t) in the Gaussian ensemble via UUP and standard normal tail. -/
def claim_9 : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N K : ℕ) (T : Finset (Fin N)) (σ : Fin N → ℝ) (t : Fin N) (lam : ℝ),
        2 ≤ N → 1 ≤ K → K ≤ N → 0 < T.card →
        (T.card : ℝ) ≤ α * (K : ℝ) / Real.log (N : ℝ) →
        (∀ u ∈ T, |σ u| = 1) → t ∉ T → 0 ≤ lam →
        (gaussianMatrixMeasure K N {ω | lam < |gaussianPcComp T ω σ t|}).toReal ≤
          (gaussianReal 0 1 {z | lam * Real.sqrt ((K : ℝ) / (6 * (T.card : ℝ))) < |z|}).toReal +
            C * (N : ℝ) ^ (-ρ / α)

-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 so that log N > 0 and N^(-rho/alpha)
-- is well-defined; 1 <= K <= N follows Section 1.4.
/-- Lemma 6.3 (teo:GaussERP): The Gaussian ensemble obeys ERP with oversampling factor log N. -/
def claim_10 : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N K : ℕ) (T : Finset (Fin N)) (σ : Fin N → ℝ),
        2 ≤ N → 1 ≤ K → K ≤ N →
        (T.card : ℝ) ≤ α * (K : ℝ) / Real.log (N : ℝ) →
        (∀ t ∈ T, |σ t| = 1) →
        HighProbability (gaussianMatrixMeasure K N) (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => CertificateRect (gaussianMatrix ω) T σ)

-- [REPAIR] NON_DEGENERACY: Impose N > 0, lam >= 0, and V != 0 so that the denominator
-- 2 ||V||_2^2 in the Hoeffding exponent is strictly positive and avoids the 0/0 = 0 default.
-- [REPAIR] CONDITIONING_REPRESENTATION: Because F_{Omega T^c} and V are independent,
-- conditioning on V fixes V while keeping the entries of F_{Omega T^c} i.i.d. symmetric Bernoulli.
/-- Proposition 6.4 (teo:simple-binary): Conditional on V, components of P^c for the binary ensemble are independent and obey the Hoeffding tail bound. -/
def claim_11 : Prop :=
  ∀ (N K : ℕ) (T : Finset (Fin N)) (V : Fin K → ℝ), 0 < N → V ≠ 0 →
    let μ : Measure (Fin K × {t : Fin N // t ∉ T} → Bool) :=
      Measure.pi fun _ => symBernoulliMeasure
    let Pc : (Fin K × {t : Fin N // t ∉ T} → Bool) → {t : Fin N // t ∉ T} → ℝ :=
      fun ω t => ∑ k : Fin K, (if ω (k, t) then (1 : ℝ) else -1) / Real.sqrt (N : ℝ) * V k
    iIndepFun (fun t ω => Pc ω t) μ ∧
    ∀ (t : {t : Fin N // t ∉ T}) (lam : ℝ), 0 ≤ lam →
      (μ {ω | lam < |Pc ω t|}).toReal ≤
        2 * Real.exp (-(lam ^ 2 * (N : ℝ)) / (2 * l2Sq V))

-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 so that log N > 0 and N^(-rho/alpha)
-- is well-defined; 1 <= K <= N follows Section 1.4.
/-- Lemma 6.5 (teo:binaryERP): The binary ensemble obeys ERP with oversampling factor log N. -/
def claim_12 : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N K : ℕ) (T : Finset (Fin N)) (σ : Fin N → ℝ),
        2 ≤ N → 1 ≤ K → K ≤ N →
        (T.card : ℝ) ≤ α * (K : ℝ) / Real.log (N : ℝ) →
        (∀ t ∈ T, |σ t| = 1) →
        HighProbability (binaryMatrixMeasure K N) (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => CertificateRect (binaryMatrix ω) T σ)

-- [REPAIR] NON_DEGENERACY: Require lam >= 0 and a != 0 so the Bernstein tail threshold
-- is nonnegative and the denominator 4 (sigma^2 + lam ||a||_inf / (3 sqrt 2)) is strictly positive.
/-- Lemma 6.6 (ms-lemma): Bernstein concentration inequality for centered i.i.d. Bernoulli complex sums. -/
def claim_13 : Prop :=
  ∀ (N : ℕ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (a : Fin N → ℂ) (lam : ℝ),
    a ≠ 0 → 0 ≤ lam →
    let σSq : ℝ := τ * (1 - τ) * l2SqC a
    (fourierSampleMeasure N τ hτ0.le hτ1.le
      {ω | lam < ‖∑ k : Fin N, (((if ω k then (1 : ℝ) else 0) - τ : ℝ) : ℂ) * a k‖}).toReal ≤
      4 * Real.exp (-(lam ^ 2) / (4 * (σSq + lam * linfC a / (3 * Real.sqrt 2))))

-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 so that log N > 0; tau in (0, 1) gives
-- expected row count K = tau * N, and complex sign vectors satisfy ||sigma(t)|| = 1.
/-- Lemma 6.7 (teo:FourierERP): The Fourier ensemble obeys ERP with oversampling factor log N. -/
def claim_14 : Prop :=
  ∃ α₀ ρ : ℝ, 0 < α₀ ∧ 0 < ρ ∧
    ∀ α : ℝ, 0 < α → α ≤ α₀ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
        (T : Finset (Fin N)) (σ : Fin N → ℂ),
        2 ≤ N →
        (T.card : ℝ) ≤ α * (τ * (N : ℝ)) / Real.log (N : ℝ) →
        (∀ t ∈ T, ‖σ t‖ = 1) →
        HighProbability (fourierSampleMeasure N τ hτ0.le hτ1.le) (C * (N : ℝ) ^ (-ρ / α))
          (fun ω => CertificateC (fourierMatrix ω) T σ)

-- [REPAIR] ASYMPTOTIC_DOMAIN: Require N >= 2 and 1 <= m <= N so that log N > 0
-- and the support bound m is a valid positive sparsity level in Z_N.
/-- Proposition 7.1 (entropy-prop): Universal Kolmogorov entropy bound for U_m in the X norm. -/
def claim_15 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N m : ℕ) (r : ℝ), 2 ≤ N → 1 ≤ m → m ≤ N →
      ((N : ℝ) ^ (-2 : ℤ)) < r →
      kolmogorovEntropy xNorm (· - ·) (Um N m) r ≤
        C * (m : ℝ) * Real.log (N : ℝ) * min (r ^ (-2 : ℤ) * Real.log (N : ℝ)) 1

-- [REPAIR] REPRESENTATION: Any n-dimensional complex Hilbert space with orthonormal
-- basis e_1,...,e_n is identified with C^n = Fin n -> C equipped with the standard l_2 norm
-- and canonical basis; an arbitrary norm on C^n is represented by a faithful C-seminorm.
/-- Lemma 10.1 (entropy-lemma): Dual Sudakov inequality for Kolmogorov entropy of the Hilbert unit ball. -/
def claim_16 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (normY : Seminorm ℂ (Fin n → ℂ)),
      (∀ x, normY x = 0 → x = 0) →
      ∀ r : ℝ, 0 < r →
        kolmogorovEntropy normY (· - ·) {x : Fin n → ℂ | l2C x < 1} r ≤
          C * (r ^ (-2 : ℤ)) *
            (∫ Z, normY (fun j => (Z j : ℂ))
              ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) ^ 2

-- [REPAIR] NON_DEGENERACY: Require N >= 2 so that sqrt(log N) > 0; at N = 1, log 1 = 0
-- would force the RHS to 0 while the LHS expectation is strictly positive for f != 0.
/-- Lemma 10.2 (guff): Expected X-norm bound for randomized Gaussian and symmetric Bernoulli signs. -/
def claim_17 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ f : Fin N → ℂ,
      (∫ Z, xNorm (fun t => (Z t : ℂ) * f t)
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 1)) ≤
        C * Real.sqrt (Real.log (N : ℝ)) * l2C f ∧
      (∫ Z, xNorm (fun t => (if Z t then (1 : ℂ) else -1) * f t)
        ∂(Measure.pi fun _ : Fin N => symBernoulliMeasure)) ≤
        C * Real.sqrt (Real.log (N : ℝ)) * l2C f

-- [REPAIR] TYPO_FIX: In L2680-L2681 the paper writes subset E of l_2(Z_N), an obvious typo
-- for a nonempty index subset E of Z_N (as used immediately in l_2(E) and |E| in L2681-L2693).
-- [REPAIR] NON_DEGENERACY: Require N >= 2 so that log N > 0; at N = 1, log 1 = 0
-- would vanish on the RHS while the covering entropy of the unit ball in C is positive for r < 1.
/-- Corollary 10.3 (corby): Kolmogorov entropy bound for the unit ball of l_2(E) in the X norm. -/
def claim_18 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ (E : Finset (Fin N)), E.Nonempty →
      ∀ r : ℝ, 0 < r →
        kolmogorovEntropy xNorm (· - ·)
          {f : Fin N → ℂ | l2C f < 1 ∧ ∀ t, t ∉ E → f t = 0} r ≤
          C * (r ^ (-2 : ℤ)) * (E.card : ℝ) * Real.log (N : ℝ)

-- [REPAIR] CONSTANT_DISAMBIGUATION: The paper reuses the symbol C for distinct absolute
-- constants in the hypotheses (r >= C_0 sqrt(log N), m >= C_0) and in the reduced parameters
-- (m/2 + C sqrt m, sqrt 2 + C / sqrt m, - C sqrt(log N)); if C_0 = C then the reduced radius
-- would become negative at the boundary r = C sqrt(log N). Separating C_0 and C preserves the
-- exact statement and ensures positive reduced radius. Require N >= 2 so log N > 0.
/-- Lemma 10.4: Bourgain support-reduction inequality for covering numbers of U_m in the X norm. -/
def claim_19 : Prop :=
  ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧
    ∀ (N m : ℕ) (r : ℝ), 2 ≤ N →
      C₀ * Real.sqrt (Real.log (N : ℝ)) ≤ r →
      C₀ ≤ (m : ℝ) →
      coveringNumber xNorm (· - ·) (Um N m) r ≤
        coveringNumber xNorm (· - ·)
          (Um N (Nat.floor ((m : ℝ) / 2 + C * Real.sqrt (m : ℝ))))
          (r / (Real.sqrt 2 + C / Real.sqrt (m : ℝ)) - C * Real.sqrt (Real.log (N : ℝ)))

end Audit.A11488
