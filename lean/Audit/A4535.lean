import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4535

open scoped BigOperators

abbrev Vec (d : ℕ) := Fin d → ℝ

noncomputable def vnorm {d : ℕ} (x : Vec d) : ℝ :=
  Real.sqrt (∑ k, (x k) ^ 2)

noncomputable def vdot {d : ℕ} (x y : Vec d) : ℝ :=
  ∑ k, x k * y k

noncomputable def expVal {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂P

noncomputable def pvar {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - expVal P X) ^ 2 ∂P

noncomputable def pskew {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) : ℝ :=
  (∫ ω, |X ω - expVal P X| ^ 3 ∂P) / (pvar P X) ^ (3 / 2 : ℝ)

def IsSubExp {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (X : Ω → ℝ) (μ v : ℝ) : Prop :=
  expVal P X = μ ∧
    ∀ t : ℝ, |t| < 1 / v →
      (∫ ω, Real.exp (t * (X ω - μ)) ∂P) ≤
        Real.exp ((1 / 2 : ℝ) * v ^ 2 * t ^ 2)

noncomputable def medianList (l : List ℝ) : ℝ :=
  let s := l.mergeSort (· ≤ ·)
  if Even s.length then
    (s.getD (s.length / 2 - 1) 0 + s.getD (s.length / 2) 0) / 2
  else
    s.getD (s.length / 2) 0

noncomputable def medianFamily {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  medianList (List.ofFn x)

noncomputable def stdNormalCDF (z : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic z)

noncomputable def stdNormalCDFInv (p : ℝ) : ℝ :=
  Function.invFun stdNormalCDF p

noncomputable def Ceps (ε : ℝ) : ℝ :=
  Real.sqrt (2 * Real.pi) * Real.exp ((1 / 2 : ℝ) * (stdNormalCDFInv (1 - ε)) ^ 2)

noncomputable def rademacherLaw : MeasureTheory.Measure ℝ :=
  ENNReal.ofReal (1 / 2 : ℝ) •
    (MeasureTheory.Measure.dirac (-1) + MeasureTheory.Measure.dirac 1)

noncomputable def quadGrad {d : ℕ} (w wstar : Vec d) (x : Vec d) (ξ : ℝ) : Vec d :=
  fun k => x k * (vdot x (w - wstar) - ξ)

noncomputable def vecVariance {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (X : Ω → Vec d) : ℝ :=
  ∫ ω, (vnorm (X ω - (fun k => expVal P (fun ω' => X ω' k)))) ^ 2 ∂P

def RegressionRademacher {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (x : Ω → Vec d) (ξ : Ω → ℝ) (σ : ℝ) : Prop :=
  (∀ k : Fin d, MeasureTheory.Measure.map (fun ω => x ω k) P = rademacherLaw) ∧
  ProbabilityTheory.iIndepFun (fun k ω => x ω k) P ∧
  MeasureTheory.Measure.map ξ P =
    ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ ∧
  ProbabilityTheory.IndepFun ξ x P

def claim_1 : Prop :=
  ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (x : Ω → Vec d) (ξ : Ω → ℝ) (σ : ℝ)
    (W : Set (Vec d)) (w wstar : Vec d),
    wstar ∈ W →
    RegressionRademacher P x ξ σ →
    vecVariance P (fun ω => quadGrad w wstar (x ω) (ξ ω)) =
      (d - 1 : ℝ) * (vnorm (w - wstar)) ^ 2 + (d : ℝ) * σ ^ 2 ∧
    ∀ k : Fin d,
      pskew P (fun ω => quadGrad w wstar (x ω) (ξ ω) k) ≤ 480

def claim_2 : Prop :=
  ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (x : Ω → Vec d) (ξ : Ω → ℝ) (σ : ℝ)
    (W : Set (Vec d)) (w wstar : Vec d) (k : Fin d),
    wstar ∈ W →
    RegressionRademacher P x ξ σ →
    IsSubExp P (fun ω => quadGrad w wstar (x ω) (ξ ω) k)
      (expVal P (fun ω => quadGrad w wstar (x ω) (ξ ω) k))
      (Real.sqrt (σ ^ 2 + (vnorm (w - wstar)) ^ 2))

def RegressionGaussian {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) (x : Ω → Vec d) (ξ : Ω → ℝ) (σ : ℝ) : Prop :=
  (∀ k : Fin d,
    MeasureTheory.Measure.map (fun ω => x ω k) P = ProbabilityTheory.gaussianReal 0 1) ∧
  ProbabilityTheory.iIndepFun (fun k ω => x ω k) P ∧
  MeasureTheory.Measure.map ξ P =
    ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ ∧
  ProbabilityTheory.IndepFun ξ x P

def claim_3 : Prop :=
  ∀ (d : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (x : Ω → Vec d) (ξ : Ω → ℝ) (σ : ℝ)
    (W : Set (Vec d)) (w wstar : Vec d),
    wstar ∈ W →
    RegressionGaussian P x ξ σ →
    vecVariance P (fun ω => quadGrad w wstar (x ω) (ξ ω)) =
      (d + 1 : ℝ) * (vnorm (w - wstar)) ^ 2 + (d : ℝ) * σ ^ 2 ∧
    ∀ k : Fin d,
      pskew P (fun ω => quadGrad w wstar (x ω) (ξ ω) k) ≤ 429

def claim_4 : Prop :=
  ∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (Y : Fin n → Ω → ℝ) (Y0 : Ω → ℝ) (μ σ : ℝ),
    0 < n → 0 < σ →
    ProbabilityTheory.iIndepFun Y P →
    (∀ i : Fin n, ProbabilityTheory.IdentDistrib (Y i) Y0 P P) →
    expVal P Y0 = μ → pvar P Y0 = σ ^ 2 →
    MeasureTheory.Integrable (fun ω => |Y0 ω - μ| ^ 3) P →
    ∀ s : ℝ,
      |P.real {ω | Real.sqrt (n : ℝ) * (((∑ i, Y i ω) / (n : ℝ)) - μ) / σ ≤ s} -
        stdNormalCDF s| ≤
        (4748 / 10000 : ℝ) * (∫ ω, |Y0 ω - μ| ^ 3 ∂P) /
          (σ ^ 3 * Real.sqrt (n : ℝ))

def claim_5 : Prop :=
  ∀ (n : ℕ) (Ω α : Type*) [MeasurableSpace Ω] [MeasurableSpace α]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Fin n → Ω → α) (g : (Fin n → α) → ℝ) (c : Fin n → ℝ),
    ProbabilityTheory.iIndepFun X P →
    (∀ i j : Fin n, ProbabilityTheory.IdentDistrib (X i) (X j) P P) →
    (∀ (j : Fin n) (x : Fin n → α) (y : α),
      |g (Function.update x j y) - g x| ≤ c j) →
    ∀ t : ℝ, 0 ≤ t →
      P.real {ω | g (fun i => X i ω) -
        expVal P (fun ω' => g (fun i => X i ω')) ≥ t} ≤
          Real.exp (-2 * t ^ 2 / (∑ j, (c j) ^ 2)) ∧
      P.real {ω | g (fun i => X i ω) -
        expVal P (fun ω' => g (fun i => X i ω')) ≤ -t} ≤
          Real.exp (-2 * t ^ 2 / (∑ j, (c j) ^ 2))

def claim_6 : Prop :=
  ∀ (n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Fin n → Ω → ℝ) (μ v : ℝ),
    0 < n → 0 < v →
    ProbabilityTheory.iIndepFun X P →
    (∀ i j : Fin n, ProbabilityTheory.IdentDistrib (X i) (X j) P P) →
    (∀ i : Fin n, IsSubExp P (X i) μ v) →
    ∀ t : ℝ, 0 ≤ t →
      P.real {ω | |((∑ i, X i ω) / (n : ℝ)) - μ| ≥ t} ≤
        2 * Real.exp (-(n : ℝ) * min (t / (2 * v)) (t ^ 2 / (2 * v ^ 2)))

noncomputable def workerAvg {m n : ℕ} {Ω : Type*}
    (X : Fin m → Fin n → Ω → ℝ) (i : Fin m) (ω : Ω) : ℝ :=
  (∑ j, X i j ω) / (n : ℝ)

noncomputable def normalCDF {m n : ℕ} {Ω : Type*}
    (B : Finset (Fin m)) (α : ℝ) (X : Fin m → Fin n → Ω → ℝ)
    (z : ℝ) (ω : Ω) : ℝ :=
  (1 / ((1 - α) * (m : ℝ))) *
    ∑ i ∈ Finset.univ \ B, if workerAvg X i ω ≤ z then 1 else 0

noncomputable def allCDF {m n : ℕ} {Ω : Type*}
    (X : Fin m → Fin n → Ω → ℝ) (z : ℝ) (ω : Ω) : ℝ :=
  (1 / (m : ℝ)) * ∑ i, if workerAvg X i ω ≤ z then 1 else 0

noncomputable def medianOfWorkerAvgs {m n : ℕ} {Ω : Type*}
    (X : Fin m → Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  medianFamily (fun i => workerAvg X i ω)

def claim_7 : Prop :=
  ∀ (m n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Fin m → Fin n → Ω → ℝ) (X0 : Ω → ℝ)
    (B : Finset (Fin m)) (α μ σ γ t ε : ℝ),
    0 < m → 0 < n → α < 1 → 0 < t → 0 < ε →
    (B.card : ℝ) = α * (m : ℝ) →
    ProbabilityTheory.iIndepFun
      (fun p : {p : Fin m × Fin n // p.1 ∉ B} => X p.1.1 p.1.2) P →
    (∀ i j : Fin m, i ∉ B → j ∉ B → ∀ k l : Fin n,
      ProbabilityTheory.IdentDistrib (X i k) (X j l) P P) →
    expVal P X0 = μ → pvar P X0 = σ ^ 2 → pskew P X0 = γ →
    α + Real.sqrt (t / ((m : ℝ) * (1 - α))) +
        (4748 / 10000 : ℝ) * γ / Real.sqrt (n : ℝ) ≤ 1 / 2 - ε →
    1 - 4 * Real.exp (-2 * t) ≤
      P.real {ω |
        normalCDF B α X
          (μ + Ceps ε * (σ / Real.sqrt (n : ℝ)) *
            (α + Real.sqrt (t / ((m : ℝ) * (1 - α))) +
              (4748 / 10000 : ℝ) * γ / Real.sqrt (n : ℝ))) ω ≥ 1 / 2 + α ∧
        normalCDF B α X
          (μ - Ceps ε * (σ / Real.sqrt (n : ℝ)) *
            (α + Real.sqrt (t / ((m : ℝ) * (1 - α))) +
              (4748 / 10000 : ℝ) * γ / Real.sqrt (n : ℝ))) ω ≤ 1 / 2 - α}

def claim_8 : Prop :=
  ∀ (m n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (X : Fin m → Fin n → Ω → ℝ) (X0 : Ω → ℝ)
    (B : Finset (Fin m)) (α μ σ γ t ε : ℝ),
    0 < m → 0 < n → α < 1 → 0 < t → 0 < ε →
    (B.card : ℝ) = α * (m : ℝ) →
    ProbabilityTheory.iIndepFun
      (fun p : {p : Fin m × Fin n // p.1 ∉ B} => X p.1.1 p.1.2) P →
    (∀ i j : Fin m, i ∉ B → j ∉ B → ∀ k l : Fin n,
      ProbabilityTheory.IdentDistrib (X i k) (X j l) P P) →
    expVal P X0 = μ → pvar P X0 = σ ^ 2 → pskew P X0 = γ →
    α + Real.sqrt (t / ((m : ℝ) * (1 - α))) +
        (4748 / 10000 : ℝ) * γ / Real.sqrt (n : ℝ) ≤ 1 / 2 - ε →
    1 - 4 * Real.exp (-2 * t) ≤
      P.real {ω |
        allCDF X
          (μ + Ceps ε * (σ / Real.sqrt (n : ℝ)) *
            (α + Real.sqrt (t / ((m : ℝ) * (1 - α))) +
              (4748 / 10000 : ℝ) * γ / Real.sqrt (n : ℝ))) ω ≥ 1 / 2 ∧
        allCDF X
          (μ - Ceps ε * (σ / Real.sqrt (n : ℝ)) *
            (α + Real.sqrt (t / ((m : ℝ) * (1 - α))) +
              (4748 / 10000 : ℝ) * γ / Real.sqrt (n : ℝ))) ω ≤ 1 / 2 ∧
        |medianOfWorkerAvgs X ω - μ| ≤
          Ceps ε * (σ / Real.sqrt (n : ℝ)) *
            (α + Real.sqrt (t / ((m : ℝ) * (1 - α))) +
              (4748 / 10000 : ℝ) * γ / Real.sqrt (n : ℝ))}

noncomputable def frobSq {d : ℕ} (U : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i, ∑ j, (U i j) ^ 2

noncomputable def psiCoord {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (p : Vec d) (k : Fin d) (U : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) : ℝ :=
  (H⁻¹.mulVec p) k - (((U + H)⁻¹).mulVec (v + p)) k

noncomputable def ellCoord {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (p : Vec d) (k : Fin d) (U : Matrix (Fin d) (Fin d) ℝ) (v : Vec d) : ℝ :=
  (H⁻¹.mulVec (U.mulVec (H⁻¹.mulVec p))) k - (H⁻¹.mulVec v) k

def HGeLam {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) : Prop :=
  ∀ x : Vec d, lam * (vnorm x) ^ 2 ≤ vdot x (H.mulVec x)

def claim_9 : Prop :=
  ∀ (d : ℕ) (H : Matrix (Fin d) (Fin d) ℝ) (p : Vec d) (lam : ℝ) (k : Fin d),
    0 < lam → Matrix.IsSymm H → HGeLam H lam → IsUnit H.det →
    ∃ ell : (Matrix (Fin d) (Fin d) ℝ × Vec d) →ₗ[ℝ] ℝ,
      (∀ (U : Matrix (Fin d) (Fin d) ℝ) (v : Vec d),
        ell (U, v) = ellCoord H p k U v) ∧
      ∀ (U : Matrix (Fin d) (Fin d) ℝ) (v : Vec d),
        frobSq U + (vnorm v) ^ 2 ≤ lam ^ 2 / 4 →
        |psiCoord H p k U v - ellCoord H p k U v| ≤
          ((lam + 2 * vnorm p) / lam ^ 3) * (frobSq U + (vnorm v) ^ 2)

def claim_10 : Prop :=
  ∀ (n : ℕ) (Ω X : Type*) [MeasurableSpace Ω]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (Xs : Fin n → Ω → X) (X0 : Ω → X) (f : X → ℝ) (ell : X →ₗ[ℝ] ℝ)
    (θ Mθ : ℝ),
    0 < n → 0 < θ → 0 < Mθ →
    ProbabilityTheory.iIndepFun Xs P →
    (∀ i : Fin n, ProbabilityTheory.IdentDistrib (Xs i) X0 P P) →
    MeasureTheory.Integrable X0 P →
    (∫ ω, X0 ω ∂P) = 0 →
    MeasureTheory.Integrable (fun ω => ‖X0 ω‖ ^ 2) P →
    MeasureTheory.Integrable (fun ω => ‖X0 ω‖ ^ 3) P →
    MeasureTheory.Integrable (fun ω => (ell (X0 ω)) ^ 2) P →
    MeasureTheory.Integrable (fun ω => |ell (X0 ω)| ^ 3) P →
    (∀ x : X, ‖x‖ ≤ θ → |f x - ell x| ≤ (Mθ / 2) * ‖x‖ ^ 2) →
    let sig := Real.sqrt (∫ ω, (ell (X0 ω)) ^ 2 ∂P)
    let nu2 := (∫ ω, ‖X0 ω‖ ^ 2 ∂P) ^ (1 / 2 : ℝ)
    let nu3 := (∫ ω, ‖X0 ω‖ ^ 3 ∂P) ^ (1 / 3 : ℝ)
    let zeta := (∫ ω, |ell (X0 ω)| ^ 3 ∂P) ^ (1 / 3 : ℝ) / sig
    let c0 : ℝ := 1393 / 10000
    let c1 : ℝ := 23356 / 10000
    let c20 := (Mθ / (2 * sig)) * (2 * (2 / Real.pi) ^ (1 / 6 : ℝ))
    let c21 := (Mθ / (2 * sig)) * (2 + (2 : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ))
    let c30 := (Mθ / (2 * sig)) * (((8 / Real.pi) ^ (1 / 6 : ℝ)) / (n : ℝ) ^ (1 / 3 : ℝ))
    let c31 := (Mθ / (2 * sig)) * (2 / (n : ℝ) ^ (1 / 2 : ℝ))
    let c4 := min (nu2 ^ 2 / (θ ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)))
      ((2 * nu2 ^ 3 + nu3 ^ 3 / (n : ℝ) ^ (1 / 2 : ℝ)) / (θ ^ 3 * (n : ℝ)))
    let c := c0 + c1 * zeta ^ 3 + (c20 + c21 * zeta) * nu2 ^ 2 +
      (c30 + c31 * zeta) * nu3 ^ 2 + c4
    0 < sig →
    ∀ z : ℝ,
      |P.real {ω | f ((n : ℝ)⁻¹ • ∑ i, Xs i ω) / (sig / Real.sqrt (n : ℝ)) ≤ z} -
        stdNormalCDF z| ≤ c / Real.sqrt (n : ℝ)

noncomputable def avgMat {d n : ℕ} {Ω : Type*}
    (U : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  (n : ℝ)⁻¹ • ∑ j, U j ω

noncomputable def avgVec {d n : ℕ} {Ω : Type*}
    (V : Fin n → Ω → Vec d) (ω : Ω) : Vec d :=
  (n : ℝ)⁻¹ • ∑ j, V j ω

def claim_11 : Prop :=
  ∀ (d n : ℕ) (Ω : Type*) [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (U : Fin n → Ω → Matrix (Fin d) (Fin d) ℝ)
    (V : Fin n → Ω → Vec d)
    (U0 : Ω → Matrix (Fin d) (Fin d) ℝ) (V0 : Ω → Vec d)
    (H : Matrix (Fin d) (Fin d) ℝ) (p : Vec d) (lam : ℝ) (k : Fin d),
    0 < n → 0 < lam → Matrix.IsSymm H → HGeLam H lam → IsUnit H.det →
    ProbabilityTheory.iIndepFun (fun j ω => (U j ω, V j ω)) P →
    (∀ i : Fin n,
      ProbabilityTheory.IdentDistrib (fun ω => (U i ω, V i ω))
        (fun ω => (U0 ω, V0 ω)) P P) →
    MeasureTheory.Integrable (fun ω => frobSq (U0 ω) + (vnorm (V0 ω)) ^ 2) P →
    MeasureTheory.Integrable
      (fun ω => (frobSq (U0 ω) + (vnorm (V0 ω)) ^ 2) ^ (3 / 2 : ℝ)) P →
    MeasureTheory.Integrable (fun ω => (ellCoord H p k (U0 ω) (V0 ω)) ^ 2) P →
    MeasureTheory.Integrable (fun ω => |ellCoord H p k (U0 ω) (V0 ω)| ^ 3) P →
    let sig := Real.sqrt (∫ ω, (ellCoord H p k (U0 ω) (V0 ω)) ^ 2 ∂P)
    let nu2 := (∫ ω, frobSq (U0 ω) + (vnorm (V0 ω)) ^ 2 ∂P) ^ (1 / 2 : ℝ)
    let nu3 := (∫ ω, (frobSq (U0 ω) + (vnorm (V0 ω)) ^ 2) ^ (3 / 2 : ℝ) ∂P) ^ (1 / 3 : ℝ)
    let zeta := (∫ ω, |ellCoord H p k (U0 ω) (V0 ω)| ^ 3 ∂P) ^ (1 / 3 : ℝ) / sig
    let c0 : ℝ := 1393 / 10000
    let c1 : ℝ := 23356 / 10000
    let pref := (lam + 2 * vnorm p) / lam ^ 3
    let c20 := pref * (2 * (2 / Real.pi) ^ (1 / 6 : ℝ))
    let c21 := pref * (2 + (2 : ℝ) ^ (2 / 3 : ℝ) / (n : ℝ) ^ (1 / 6 : ℝ))
    let c30 := pref * (((8 / Real.pi) ^ (1 / 6 : ℝ)) / (n : ℝ) ^ (1 / 3 : ℝ))
    let c31 := pref * (2 / (n : ℝ) ^ (1 / 2 : ℝ))
    let c4 := min (4 * nu2 ^ 2 / (lam ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)))
      ((16 * nu2 ^ 3 + 8 * nu3 ^ 3 / (n : ℝ) ^ (1 / 2 : ℝ)) / (lam ^ 3 * (n : ℝ)))
    let ck := c0 + c1 * zeta ^ 3 +
      (1 / sig) * ((c20 + c21 * zeta) * nu2 ^ 2 + (c30 + c31 * zeta) * nu3 ^ 2) + c4
    0 < sig →
    ∀ z : ℝ,
      |P.real {ω | psiCoord H p k (avgMat U ω) (avgVec V ω) /
          (sig / Real.sqrt (n : ℝ)) ≤ z} - stdNormalCDF z| ≤
        ck / Real.sqrt (n : ℝ)

end Audit.A4535
