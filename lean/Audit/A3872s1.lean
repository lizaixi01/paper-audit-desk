import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3872s1

open MeasureTheory

noncomputable def optVal {E : Type*} (f : E → ℝ) : ℝ :=
  sInf (Set.range f)

noncomputable def Df {E : Type*} (f : E → ℝ) (x1 : E) (L : ℝ) : ℝ :=
  Real.sqrt ((2 * (f x1 - optVal f)) / L)

noncomputable def DX {E : Type*} [NormedAddCommGroup E] (x1 xStar : E) : ℝ :=
  ‖x1 - xStar‖

noncomputable def smoothDenom (L : ℝ) (γ : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, (2 * γ k - L * (γ k) ^ 2)

noncomputable def pMass (L : ℝ) (γ : ℕ → ℝ) (N k : ℕ) : ℝ :=
  if k ∈ Finset.Icc 1 N then
    (2 * γ k - L * (γ k) ^ 2) / smoothDenom L γ N
  else 0

noncomputable def rsgTrajectory (n d : ℕ) (Ω : Type)
    (x1 : EuclideanSpace ℝ (Fin n))
    (γ : ℕ → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
  fun k =>
    Nat.rec (fun _ => x1)
      (fun j prev => fun ω =>
        prev ω - γ (j + 1) • G (prev ω) (ξ (j + 1) ω)) k

noncomputable def pastXi (d : ℕ) (Ω : Type)
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    Fin (k - 1) → EuclideanSpace ℝ (Fin d) :=
  fun j => ξ (j.val + 1) ω

def IsBoundedMeasurable {α : Type*} [MeasurableSpace α] (h : α → ℝ) : Prop :=
  Measurable h ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |h z| ≤ C

noncomputable def AssumptionA1 (n d : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω)
    (x1 : EuclideanSpace ℝ (Fin n))
    (γ : ℕ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (σ : ℝ) : Prop :=
  0 ≤ σ ∧
  ∀ k : ℕ, 1 ≤ k →
    (let xk : Ω → EuclideanSpace ℝ (Fin n) :=
      rsgTrajectory n d Ω x1 γ G ξ (k - 1);
     let gk : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω => G (xk ω) (ξ k ω);
     let dfk : Ω → EuclideanSpace ℝ (Fin n) :=
      fun ω => gradient f (xk ω);
     MeasureTheory.Integrable gk μ ∧
     MeasureTheory.Integrable dfk μ ∧
     MeasureTheory.Integrable (fun ω => ‖gk ω - dfk ω‖ ^ 2) μ ∧
     (∀ h : (Fin (k - 1) → EuclideanSpace ℝ (Fin d)) → ℝ,
       IsBoundedMeasurable h →
       MeasureTheory.Integrable (fun ω => h (pastXi d Ω ξ k ω) • gk ω) μ ∧
       MeasureTheory.Integrable (fun ω => h (pastXi d Ω ξ k ω) • dfk ω) μ ∧
       (∫ ω, h (pastXi d Ω ξ k ω) • gk ω ∂μ) =
         ∫ ω, h (pastXi d Ω ξ k ω) • dfk ω ∂μ) ∧
     (∀ h : (Fin (k - 1) → EuclideanSpace ℝ (Fin d)) → ℝ,
       IsBoundedMeasurable h →
       (∀ z, 0 ≤ h z) →
       (∫ ω, h (pastXi d Ω ξ k ω) * ‖gk ω - dfk ω‖ ^ 2 ∂μ) ≤
         σ ^ 2 * (∫ ω, h (pastXi d Ω ξ k ω) ∂μ)))

noncomputable def claim_1 : Prop :=
  ∀ (n d : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure μ →
    ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (L : ℝ)
      (x1 : EuclideanSpace ℝ (Fin n))
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
      (σ : ℝ)
      (γ : ℕ → ℝ),
      0 < L →
      Differentiable ℝ f →
      (∃ c : ℝ, ∀ x, c ≤ f x) →
      (∀ x y, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) →
      (∀ k : ℕ, 1 ≤ k → Measurable (ξ k)) →
      Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin d) => G p.1 p.2) →
      AssumptionA1 n d Ω μ x1 γ f G ξ σ →
      (∀ k : ℕ, 1 ≤ k → 0 < γ k ∧ γ k < 2 / L) →
      (∀ k : ℕ, 1 ≤ k →
        MeasureTheory.Integrable (fun ω => ‖gradient f (rsgTrajectory n d Ω x1 γ G ξ (k - 1) ω)‖ ^ 2) μ ∧
        MeasureTheory.Integrable (fun ω => f (rsgTrajectory n d Ω x1 γ G ξ (k - 1) ω)) μ) →
      (∀ (N : ℕ), 1 ≤ N →
        (1 / L) * (∑ k ∈ Finset.Icc 1 N,
          pMass L γ N k * (∫ ω, ‖gradient f (rsgTrajectory n d Ω x1 γ G ξ (k - 1) ω)‖ ^ 2 ∂μ))
        ≤ (Df f x1 L ^ 2 + σ ^ 2 * (∑ k ∈ Finset.Icc 1 N, (γ k) ^ 2)) / smoothDenom L γ N) ∧
      (ConvexOn ℝ Set.univ f →
        ∀ (xStar : EuclideanSpace ℝ (Fin n)), f xStar = optVal f →
          ∀ (N : ℕ), 1 ≤ N →
            (∑ k ∈ Finset.Icc 1 N,
              pMass L γ N k * (∫ ω, (f (rsgTrajectory n d Ω x1 γ G ξ (k - 1) ω) - optVal f) ∂μ))
            ≤ (DX x1 xStar ^ 2 + σ ^ 2 * (∑ k ∈ Finset.Icc 1 N, (γ k) ^ 2)) / smoothDenom L γ N)

end Audit.A3872s1
