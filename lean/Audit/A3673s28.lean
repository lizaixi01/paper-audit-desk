import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s28

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

noncomputable def average {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (u : Fin n → V) : V :=
  (n : ℝ)⁻¹ • ∑ i, u i

noncomputable def globalGradient {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} (grad : Fin n → V → V) (x : V) : V :=
  average (fun i => grad i x)

noncomputable def globalLoss {V : Type} {n : ℕ} (f : Fin n → V → ℝ) (x : V) : ℝ :=
  average (fun i => f i x)

def quadraticGradients {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (g : Fin n → V → V) : Prop :=
  ∀ i x y, g i (x + y) - g i x = g i y - g i 0

def smoothLosses {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (f : Fin n → V → ℝ) (g : Fin n → V → V) (β : ℝ) : Prop :=
  (∀ i x, HasGradientAt (f i) (g i x) x) ∧
  ∀ i x y, ‖g i x - g i y‖ ≤ β * ‖x - y‖

def lowerCurvature {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (f : Fin n → V → ℝ) (g : Fin n → V → V) (μ : ℝ) : Prop :=
  ∀ i x y, f i x + ⟪g i x, y - x⟫ + μ / 2 * ‖x - y‖ ^ 2 ≤ f i y

def hessianConditions {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {n : ℕ}
    (g : Fin n → V → V) (δ : ℝ) : Prop :=
  ∀ i x y,
    ‖(g i y - g i x) - (globalGradient g y - globalGradient g x)‖ ≤ δ * ‖y - x‖ ∧
    -δ * ‖y - x‖ ^ 2 ≤ ⟪g i y - g i x, y - x⟫

def sampledGradients {V Ω T : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace Ω] [MeasurableSpace T]
    {n K : ℕ} (P : Measure Ω) (draw : Fin n × Fin K → Ω → T)
    (f : Fin n → V → ℝ) (g : Fin n → V → V)
    (sampleLoss : Fin n → V → T → ℝ) (sampleGrad : Fin n → V → T → V)
    (σ : ℝ) : Prop :=
  iIndepFun draw P ∧ (∀ j, Measurable (draw j)) ∧
  (∀ i k l, P.map (draw (i,k)) = P.map (draw (i,l))) ∧
  (∀ i x t, HasGradientAt (fun y => sampleLoss i y t) (sampleGrad i x t) x) ∧
  ∀ i k x,
    Integrable (fun ω => sampleLoss i x (draw (i,k) ω)) P ∧
    (∫ ω, sampleLoss i x (draw (i,k) ω) ∂P) = f i x ∧
    Integrable (fun ω => sampleGrad i x (draw (i,k) ω)) P ∧
    (∫ ω, sampleGrad i x (draw (i,k) ω) ∂P) = g i x ∧
    Integrable (fun ω => ‖sampleGrad i x (draw (i,k) ω) - g i x‖ ^ 2) P ∧
    (∫ ω, ‖sampleGrad i x (draw (i,k) ω) - g i x‖ ^ 2 ∂P) ≤ σ ^ 2

def localUpdates {V Ω T : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n K : ℕ} (start : Ω → V) (Y : Fin n → ℕ → Ω → V)
    (draw : Fin n × Fin K → Ω → T) (sampleGrad : Fin n → V → T → V)
    (correction : Fin n → Ω → V) (η : ℝ) : Prop :=
  (∀ i ω, Y i 0 ω = start ω) ∧
  ∀ i (k : Fin K) ω,
    Y i (k.val + 1) ω =
      Y i k.val ω - η • (sampleGrad i (Y i k.val ω) (draw (i,k) ω) + correction i ω)

def weaklyConvex {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (f : V → ℝ) (δ : ℝ) : Prop :=
  ∀ x : V, ConvexOn ℝ Set.univ (fun y => f y + δ / 2 * ‖y - x‖ ^ 2)

noncomputable def logSize (t : ℝ) : ℝ :=
  if t = 0 then 0 else |Real.log (|t|)|

def weightedOutputBound {V Ω : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace Ω] {n : ℕ} (P : Measure Ω) (K R : ℕ)
    (g : Fin n → V → V) (Y : ℝ → ℕ → Fin n → ℕ → Ω → V)
    (β δ μ B : ℝ) : Prop :=
  ∃ (η : ℝ) (p : Fin R → Fin K → ℝ),
    0 < η ∧ 10 * β * η ≤ 1 ∧ 22 * δ * K * η ≤ 1 ∧ 10 * μ * K * η ≤ 1 ∧
    (∀ r k, 0 ≤ p r k) ∧ (∑ r, ∑ k, p r k) = 1 ∧
    (∑ r, ∑ k, p r k *
      ∫ ω, ‖globalGradient g (average (fun i => Y η r.val i (k.val+1) ω))‖ ^ 2 ∂P) ≤ B

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ,
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (n K R : ℕ), 0 < n → 0 < K → 1 ≤ R →
  ∀ (f : Fin n → V → ℝ) (g : Fin n → V → V) (L : Fin n → V → T → ℝ)
    (U : Fin n → V → T → V) (draw : Fin n → ℕ → Ω → T) (x : V)
    (X : ℝ → ℕ → Ω → V) (Y : ℝ → ℕ → Fin n → ℕ → Ω → V) (β δ σ : ℝ),
    0 < β → 0 ≤ δ → 0 ≤ σ → smoothLosses f g β → quadraticGradients g → hessianConditions g δ →
    sampledGradients (K := R*K) P (fun j => draw j.1 j.2.val) f g L U σ →
    (∀ η : ℝ, 0 < η → (∀ ω, X η 0 ω = x) ∧ ∀ r : ℕ, r < R →
      localUpdates (K := K) (X η r) (Y η r)
        (fun j => draw j.1 (r*K + j.2.val)) U
        (fun i ω => globalGradient g (X η r ω) - g i (X η r ω)) η ∧
      (∀ ω, X η (r+1) ω = average (fun i => Y η r i K ω)) ∧
      ∀ k : Fin K, Integrable
        (fun ω => ‖globalGradient g (average (fun i => Y η r i (k.val+1) ω))‖ ^ 2) P) →
    (∀ (μ : ℝ) (a : V), 0 < μ → lowerCurvature f g μ →
      (∀ y, globalLoss f a ≤ globalLoss f y) →
      max (20*β/μ) (max ((44*δ*K + 20*μ*K)/μ) (20*K)) ≤ (R : ℝ) →
      let D := ‖x-a‖
      let logarithmic := 1 + logSize β + logSize δ + logSize μ + logSize D +
        logSize σ + logSize R + logSize K + logSize n
      weightedOutputBound P K R g Y β δ μ (C * logarithmic ^ q *
        (β*σ^2 / (μ*R*K*n) + μ*D^2 *
          Real.exp (-(μ/(20*β+44*δ*K+20*μ*K))*R*K)))) ∧
    (∀ b : ℝ, weaklyConvex (globalLoss f) δ → b ≤ globalLoss f x →
      (∀ η : ℝ, 0 < η → 10*β*η ≤ 1 → 22*δ*K*η ≤ 1 →
        ∀ᵐ ω ∂P, b ≤ globalLoss f (X η R ω)) →
      let F := globalLoss f x - b
      weightedOutputBound P K R g Y β δ 0 (C *
        (σ * Real.sqrt (β*F) / Real.sqrt ((R:ℝ)*K*n) + (β+δ*K)*F / ((R:ℝ)*K))))

end Audit.A3673s28
