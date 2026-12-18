import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s25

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

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T]
    (P : Measure Ω) [IsProbabilityMeasure P] (n K : ℕ), 0 < n → 0 < K →
  ∀ (f : Fin n → V → ℝ) (g : Fin n → V → V) (L : Fin n → V → T → ℝ)
    (U : Fin n → V → T → V) (draw : Fin n × Fin K → Ω → T)
    (x : V) (Y : Fin n → ℕ → Ω → V) (Z : Ω → Fin n → ℕ → Ω → V)
    (b β δ σ μ η : ℝ),
    0 < β → 0 ≤ δ → 0 ≤ σ → 0 ≤ μ → 0 < η →
    10 * β * η ≤ 1 → 21 * δ * K * η ≤ 1 → 10 * μ * K * η ≤ 1 →
    hessianConditions g δ → (μ = 0 ∨ lowerCurvature f g μ) →
    smoothLosses f g β → quadraticGradients g → sampledGradients P draw f g L U σ →
    localUpdates (fun _ => x) Y draw U (fun i _ => globalGradient g x - g i x) η →
    let X := fun ω => average (fun i => Y i K ω)
    let Xnext := fun ω k ω' => average (fun i => Z ω i k ω')
    (∀ ω, localUpdates (fun _ => X ω) (Z ω) draw U
      (fun i _ => globalGradient g (X ω) - g i (X ω)) η) →
    Integrable X P → (∀ ω, Integrable (Xnext ω K) P) →
    (∀ ω (k : Fin K), Integrable (fun ω' => ‖globalGradient g (Xnext ω (k.val+1) ω')‖ ^ 2) P) →
    (∀ᵐ ω ∂P, b ≤ globalLoss f (X ω) ∧ ∀ᵐ ω' ∂P, b ≤ globalLoss f (Xnext ω K ω')) →
    let weight := fun k : ℕ => ((1 - μ * η / 6)⁻¹) ^ k
    ∀ᵐ ω ∂P, η / 6 * (∑ k ∈ range K, weight k *
      ∫ ω', ‖globalGradient g (Xnext ω (k+1) ω')‖ ^ 2 ∂P) ≤
      globalLoss f (∫ t, X t ∂P) - b -
        weight (K-1) * (globalLoss f (∫ ω', Xnext ω K ω' ∂P) - b) +
        ∑ k ∈ range K, weight k * 8 * η * (σ ^ 2 / n)

end Audit.A3673s25
