import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3872s3

open MeasureTheory
open Classical

abbrev RVec (n : ℕ) := Fin n → ℝ

noncomputable def vecNormSq {n : ℕ} (x : RVec n) : ℝ :=
  ∑ i : Fin n, (x i) ^ 2

noncomputable def vecNorm {n : ℕ} (x : RVec n) : ℝ :=
  Real.sqrt (vecNormSq x)

noncomputable def euclidGrad {n : ℕ} (f : RVec n → ℝ) (x : RVec n) : RVec n :=
  fun i : Fin n => fderiv ℝ f x (Pi.single i (1 : ℝ) : RVec n)

noncomputable def gradLipschitz {n : ℕ} (f : RVec n → ℝ) (L : ℝ) : Prop :=
  ∀ x y : RVec n, vecNorm (euclidGrad f y - euclidGrad f x) ≤ L * vecNorm (y - x)

noncomputable def optValue {n : ℕ} (f : RVec n → ℝ) : ℝ :=
  sInf (Set.range f)

noncomputable def DfValue {n : ℕ} (L : ℝ) (f : RVec n → ℝ) (x1 : RVec n) : ℝ :=
  Real.sqrt (2 * (f x1 - optValue f) / L)

noncomputable def stepGamma (L sigma Dtilde : ℝ) (N : ℕ) : ℝ :=
  if N = 0 then 1 / L
  else if sigma = 0 then 1 / L
  else min (1 / L) (Dtilde / (sigma * Real.sqrt (N : ℝ)))

noncomputable def probR (L sigma Dtilde : ℝ) (N k : ℕ) : ℝ :=
  (2 * stepGamma L sigma Dtilde N - L * (stepGamma L sigma Dtilde N) ^ 2) /
    (∑ j ∈ Finset.Icc 1 N,
      (2 * stepGamma L sigma Dtilde N - L * (stepGamma L sigma Dtilde N) ^ 2))

noncomputable def BNvalue {n : ℕ} (L sigma Dtilde : ℝ) (f : RVec n → ℝ)
    (x1 : RVec n) (N : ℕ) : ℝ :=
  L * (DfValue L f x1) ^ 2 / (N : ℝ)
    + (Dtilde + (DfValue L f x1) ^ 2 / Dtilde) * sigma / Real.sqrt (N : ℝ)

noncomputable def Sfun (Lambda : ℝ) : ℕ :=
  Int.toNat (Int.ceil (Real.log (2 / Lambda)))

noncomputable def Nfun {n : ℕ} (L sigma Dtilde eps : ℝ) (f : RVec n → ℝ)
    (x1 : RVec n) : ℕ :=
  Int.toNat (Int.ceil (max
    (32 * L ^ 2 * (DfValue L f x1) ^ 2 / eps)
    ((32 * L * (Dtilde + (DfValue L f x1) ^ 2 / Dtilde) * sigma / eps) ^ 2)))

noncomputable def Tfun (sigma Lambda eps : ℝ) : ℕ :=
  Int.toNat (Int.ceil
    (24 * ((Sfun Lambda : ℝ) + 1) * sigma ^ 2 / (Lambda * eps)))

noncomputable def eventProb {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (E : Set Ω) : ℝ :=
  (μ E).toReal

noncomputable def comapSigma {Ω β : Type} [MeasurableSpace β] (Y : Ω → β) :
    MeasurableSpace Ω :=
  MeasurableSpace.comap Y (inferInstance : MeasurableSpace β)

noncomputable def optHist {Ω : Type} {d : ℕ}
    (R : ℕ → ℕ → Ω → ℕ) (xiOpt : ℕ → ℕ → Ω → RVec d)
    (N s k : ℕ) (omega : Ω) : ℕ × (Fin (k - 1) → RVec d) :=
  (R N s omega, fun j : Fin (k - 1) => xiOpt s (j.val + 1) omega)

noncomputable def postHist {Ω : Type} {d : ℕ}
    (R : ℕ → ℕ → Ω → ℕ) (xiOpt : ℕ → ℕ → Ω → RVec d)
    (xiPost : ℕ → Ω → RVec d) (S N k : ℕ) (omega : Ω) :
    (Fin S → ℕ) × ((Fin S → Fin N → RVec d) × (Fin (k - 1) → RVec d)) :=
  (fun s : Fin S => R N s.val omega,
   (fun (s : Fin S) (j : Fin N) => xiOpt s.val (j.val + 1) omega,
    fun j : Fin (k - 1) => xiPost (j.val + 1) omega))

noncomputable def xiter {n d : ℕ} {Ω : Type}
    (G : RVec n → RVec d → RVec n) (x1 : RVec n) (gammaVal : ℝ)
    (xiOpt : ℕ → ℕ → Ω → RVec d) (s : ℕ) (omega : Ω) (m : ℕ) : RVec n :=
  Nat.rec (motive := fun _ => RVec n)
    x1 (fun j prev => prev - gammaVal • G prev (xiOpt s (j + 1) omega)) m

noncomputable def runOutput {n d : ℕ} {Ω : Type}
    (G : RVec n → RVec d → RVec n) (x1 : RVec n) (gammaVal : ℝ)
    (R : ℕ → ℕ → Ω → ℕ) (N : ℕ)
    (xiOpt : ℕ → ℕ → Ω → RVec d) (s : ℕ) (omega : Ω) : RVec n :=
  if N = 0 then x1
  else xiter G x1 gammaVal xiOpt s omega (R N s omega - 1)

noncomputable def avgGrad {n d : ℕ} {Ω : Type}
    (G : RVec n → RVec d → RVec n) (b : ℕ → RVec n)
    (xiPost : ℕ → Ω → RVec d) (T s : ℕ) (omega : Ω) : RVec n :=
  ((T : ℝ)⁻¹) • ∑ j : Fin T, G (b s) (xiPost (j.val + 1) omega)

noncomputable def selectedOutput {n d : ℕ} {Ω : Type}
    (G : RVec n → RVec d → RVec n) (x1 : RVec n) (gammaVal : ℝ)
    (R : ℕ → ℕ → Ω → ℕ) (N : ℕ)
    (xiOpt : ℕ → ℕ → Ω → RVec d)
    (xiPost : ℕ → Ω → RVec d)
    (S T : ℕ) (omega : Ω) : RVec n :=
  let b : ℕ → RVec n := fun s => runOutput G x1 gammaVal R N xiOpt s omega
  let g : ℕ → RVec n := fun s => avgGrad G b xiPost T s omega
  if h : ∃ s : Fin S, ∀ t : Fin S, vecNorm (g s.val) ≤ vecNorm (g t.val) then
    b (Classical.choose h).val
  else x1

noncomputable def callCount {Ω : Type}
    (R : ℕ → ℕ → Ω → ℕ) (S N T : ℕ) (omega : Ω) : ℕ :=
  if N = 0 then S * T
  else (∑ s : Fin S, R N s.val omega) + S * T

noncomputable def condOracleOK {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (G : RVec n → RVec d → RVec n)
    (f : RVec n → ℝ) (sigma : ℝ) (K : ℕ)
    (X : ℕ → Ω → RVec n) (xi : ℕ → Ω → RVec d)
    (H : ℕ → MeasurableSpace Ω) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ K →
    @Measurable Ω (RVec n) (H k) inferInstance (X k) ∧
    Integrable (fun omega : Ω => G (X k omega) (xi k omega)) μ ∧
    Integrable (fun omega : Ω => euclidGrad f (X k omega)) μ ∧
    Integrable (fun omega : Ω =>
      vecNormSq (G (X k omega) (xi k omega))) μ ∧
    Integrable (fun omega : Ω =>
      vecNormSq (euclidGrad f (X k omega))) μ ∧
    Integrable (fun omega : Ω =>
      vecNormSq (G (X k omega) (xi k omega) - euclidGrad f (X k omega))) μ ∧
    (∀ B : Set Ω, @MeasurableSet Ω (H k) B →
      (∫ omega in B, G (X k omega) (xi k omega) ∂μ) =
        (∫ omega in B, euclidGrad f (X k omega) ∂μ) ∧
      (∫ omega in B,
          vecNormSq (G (X k omega) (xi k omega) - euclidGrad f (X k omega)) ∂μ) ≤
        sigma ^ 2 * (μ B).toReal)

noncomputable def optimizationOracleOK {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (G : RVec n → RVec d → RVec n)
    (f : RVec n → ℝ) (sigma : ℝ) (x1 : RVec n)
    (L Dtilde : ℝ) (R : ℕ → ℕ → Ω → ℕ)
    (xiOpt : ℕ → ℕ → Ω → RVec d) : Prop :=
  ∀ (N s : ℕ), 1 ≤ N →
    condOracleOK μ G f sigma N
      (fun k omega =>
        xiter G x1 (stepGamma L sigma Dtilde N) xiOpt s omega (k - 1))
      (fun k omega => xiOpt s k omega)
      (fun k => comapSigma (optHist R xiOpt N s k))

noncomputable def postOracleOK {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (G : RVec n → RVec d → RVec n)
    (f : RVec n → ℝ) (sigma : ℝ) (x1 : RVec n) (gammaVal : ℝ)
    (R : ℕ → ℕ → Ω → ℕ) (xiOpt : ℕ → ℕ → Ω → RVec d)
    (xiPost : ℕ → Ω → RVec d) (S N T : ℕ) : Prop :=
  ∀ s : Fin S,
    condOracleOK μ G f sigma T
      (fun k omega => runOutput G x1 gammaVal R N xiOpt s.val omega)
      (fun k omega => xiPost k omega)
      (fun k => comapSigma (postHist R xiOpt xiPost S N k))

noncomputable def optRunData {Ω : Type} {d : ℕ}
    (R : ℕ → ℕ → Ω → ℕ) (xiOpt : ℕ → ℕ → Ω → RVec d)
    (N s : ℕ) (omega : Ω) : ℕ × (Fin N → RVec d) :=
  (R N s omega, fun j : Fin N => xiOpt s (j.val + 1) omega)

noncomputable def independentOptRuns {Ω : Type} [MeasurableSpace Ω] {d : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (R : ℕ → ℕ → Ω → ℕ) (xiOpt : ℕ → ℕ → Ω → RVec d)
    (S N : ℕ) : Prop :=
  (∀ s : Fin S, Measurable (optRunData R xiOpt N s.val)) ∧
  ∀ A : Fin S → Set (ℕ × (Fin N → RVec d)),
    (∀ s : Fin S, MeasurableSet (A s)) →
      μ (⋂ s : Fin S,
          {omega : Ω | optRunData R xiOpt N s.val omega ∈ A s}) =
        ∏ s : Fin S,
          μ {omega : Ω | optRunData R xiOpt N s.val omega ∈ A s}

def claim_1 : Prop :=
  ∀ (n d : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure μ →
  ∀ (f : RVec n → ℝ) (L sigma : ℝ) (x1 : RVec n) (Dtilde : ℝ)
    (G : RVec n → RVec d → RVec n)
    (R : ℕ → ℕ → Ω → ℕ)
    (xiOpt : ℕ → ℕ → Ω → RVec d)
    (xiPost : ℕ → Ω → RVec d),
    Differentiable ℝ f →
    (∃ c : ℝ, ∀ x : RVec n, c ≤ f x) →
    0 < L →
    gradLipschitz f L →
    0 ≤ sigma →
    Measurable (fun p : RVec n × RVec d => G p.1 p.2) →
    (∀ k : ℕ, 1 ≤ k → Measurable (xiPost k)) →
    (∀ N S : ℕ, 1 ≤ N → 1 ≤ S → independentOptRuns μ R xiOpt S N) →
    0 < Dtilde →
    (∀ (N s : ℕ), 1 ≤ N →
      ∀ omega : Ω, 1 ≤ R N s omega ∧ R N s omega ≤ N) →
    (∀ (N s k : ℕ), 1 ≤ N → 1 ≤ k → k ≤ N →
      eventProb μ ({omega : Ω | R N s omega = k}) =
        probR L sigma Dtilde N k) →
    optimizationOracleOK μ G f sigma x1 L Dtilde R xiOpt →
    (∀ S N T : ℕ, 1 ≤ S → 1 ≤ N → 1 ≤ T →
      postOracleOK μ G f sigma x1 (stepGamma L sigma Dtilde N)
        R xiOpt xiPost S N T) →
    (∀ (S N T : ℕ), 1 ≤ S → 1 ≤ N → 1 ≤ T →
      ∀ (lam : ℝ), 0 < lam →
        eventProb μ
          ({omega : Ω |
            vecNormSq (euclidGrad f
              (selectedOutput G x1 (stepGamma L sigma Dtilde N)
                R N xiOpt xiPost S T omega)) ≥
              2 * (4 * L * BNvalue L sigma Dtilde f x1 N
                + 3 * lam * sigma ^ 2 / (T : ℝ))}) ≤
          ((S : ℝ) + 1) / lam + ((2 : ℝ) ^ S)⁻¹) ∧
    (∀ (eps Lambda : ℝ), 0 < eps → 0 < Lambda → Lambda < 1 →
      let S0 : ℕ := Sfun Lambda
      let N0 : ℕ := Nfun L sigma Dtilde eps f x1
      let T0 : ℕ := Tfun sigma Lambda eps
      (eventProb μ
        ({omega : Ω |
          vecNormSq (euclidGrad f
            (selectedOutput G x1 (stepGamma L sigma Dtilde N0)
              R N0 xiOpt xiPost S0 T0 omega)) ≤ eps}) ≥
        1 - Lambda) ∧
      (∀ omega : Ω,
        callCount R S0 N0 T0 omega ≤ S0 * (N0 + T0)))

end Audit.A3872s3
