import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3872s2

open MeasureTheory
open scoped BigOperators

noncomputable def eNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, (x i) ^ 2)

noncomputable def grad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => fderiv ℝ f x (fun j : Fin n => if j = i then (1 : ℝ) else 0)

noncomputable def fStar {n : ℕ} (f : (Fin n → ℝ) → ℝ) : ℝ :=
  sInf (Set.range f)

noncomputable def Df {n : ℕ} (f : (Fin n → ℝ) → ℝ) (L : ℝ) (x1 : Fin n → ℝ) : ℝ :=
  Real.sqrt (2 * (f x1 - fStar f) / L)

noncomputable def DX {n : ℕ} (x1 xstar : Fin n → ℝ) : ℝ :=
  eNorm (x1 - xstar)

def rsgIter (Ω : Type) {n d : ℕ}
    (G : (Fin n → ℝ) → (Fin d → ℝ) → (Fin n → ℝ))
    (ξ : ℕ → Ω → (Fin d → ℝ))
    (x1 : Fin n → ℝ) (γ : ℕ → ℝ) : ℕ → Ω → (Fin n → ℝ) :=
  fun k =>
    Nat.rec (motive := fun _ => Ω → (Fin n → ℝ))
      (fun _ => x1)
      (fun m prev ω =>
        prev ω - γ (m + 1) • G (prev ω) (ξ (m + 1) ω))
      k

noncomputable def gammaSeq (L σ Dtilde : ℝ) (N : ℕ) : ℕ → ℝ :=
  fun _ => min (1 / L) (Dtilde / (σ * Real.sqrt (N : ℝ)))

noncomputable def stepWeight (L : ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * γ k - L * (γ k) ^ 2

noncomputable def normZ (L : ℝ) (γ : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, stepWeight L γ k

noncomputable def pR (L : ℝ) (γ : ℕ → ℝ) (N k : ℕ) : ℝ :=
  if k ∈ Finset.Icc 1 N then stepWeight L γ k / normZ L γ N else 0

noncomputable def BN {n : ℕ} (f : (Fin n → ℝ) → ℝ) (L σ Dtilde : ℝ)
    (x1 : Fin n → ℝ) (N : ℕ) : ℝ :=
  L * (Df f L x1) ^ 2 / (N : ℝ) +
    (Dtilde + (Df f L x1) ^ 2 / Dtilde) * σ / Real.sqrt (N : ℝ)

noncomputable def expectedGradNormSq {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (f : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin d → ℝ) → (Fin n → ℝ))
    (ξ : ℕ → Ω → (Fin d → ℝ)) (x1 : Fin n → ℝ)
    (γ : ℕ → ℝ) (L : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    pR L γ N k *
      ∫ ω, (eNorm (grad f (rsgIter Ω G ξ x1 γ (k - 1) ω))) ^ 2 ∂μ

noncomputable def expectedFMinusStar {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (f : (Fin n → ℝ) → ℝ)
    (G : (Fin n → ℝ) → (Fin d → ℝ) → (Fin n → ℝ))
    (ξ : ℕ → Ω → (Fin d → ℝ)) (x1 : Fin n → ℝ)
    (γ : ℕ → ℝ) (L : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N,
    pR L γ N k *
      ∫ ω, (f (rsgIter Ω G ξ x1 γ (k - 1) ω) - fStar f) ∂μ

noncomputable def AssumptionA1 {n d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (f : (Fin n → ℝ) → ℝ) (σ : ℝ)
    (G : (Fin n → ℝ) → (Fin d → ℝ) → (Fin n → ℝ))
    (ξ : ℕ → Ω → (Fin d → ℝ)) (x1 : Fin n → ℝ) (γ : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    let xk : Ω → (Fin n → ℝ) := rsgIter Ω G ξ x1 γ (k - 1);
    let Fk : MeasurableSpace Ω := MeasurableSpace.comap xk inferInstance;
    (∀ᵐ ω ∂μ,
      MeasureTheory.condExp Fk μ (fun ω' => G (xk ω') (ξ k ω')) ω = grad f (xk ω)) ∧
    (∀ᵐ ω ∂μ,
      MeasureTheory.condExp Fk μ
        (fun ω' => (eNorm (G (xk ω') (ξ k ω') - grad f (xk ω'))) ^ 2) ω ≤ σ ^ 2)

def claim_1 : Prop :=
  ∀ (n d : ℕ),
  ∀ (L σ Dtilde : ℝ), 0 < L → 0 < σ → 0 < Dtilde →
  ∀ (N : ℕ), 1 ≤ N →
  ∀ (f : (Fin n → ℝ) → ℝ),
    Differentiable ℝ f →
    BddBelow (Set.range f) →
    (∀ x y : Fin n → ℝ, eNorm (grad f y - grad f x) ≤ L * eNorm (y - x)) →
  ∀ (x1 : Fin n → ℝ),
  ∀ (Ω : Type) [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
  ∀ (G : (Fin n → ℝ) → (Fin d → ℝ) → (Fin n → ℝ)),
    Measurable (fun p : (Fin n → ℝ) × (Fin d → ℝ) => G p.1 p.2) →
  ∀ (ξ : ℕ → Ω → (Fin d → ℝ)), (∀ k : ℕ, Measurable (ξ k)) →
  AssumptionA1 μ f σ G ξ x1 (gammaSeq L σ Dtilde N) →
    (1 / L) * expectedGradNormSq μ f G ξ x1 (gammaSeq L σ Dtilde N) L N ≤
      BN f L σ Dtilde x1 N ∧
    (ConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) f →
      ∀ (xstar : Fin n → ℝ), (∀ x : Fin n → ℝ, f xstar ≤ f x) →
        expectedFMinusStar μ f G ξ x1 (gammaSeq L σ Dtilde N) L N ≤
          L * (DX x1 xstar) ^ 2 / (N : ℝ) +
            (Dtilde + (DX x1 xstar) ^ 2 / Dtilde) * σ / Real.sqrt (N : ℝ))

end Audit.A3872s2
