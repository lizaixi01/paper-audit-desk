import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s23

noncomputable def GradOf {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ x v, inner ℝ (g x) v = fderiv ℝ f x v

noncomputable def iterLocal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (η : ℝ) (corr : E) (g : ℕ → E → E) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 => iterLocal η corr g x0 k - η • (g k (iterLocal η corr g x0 k) + corr)

noncomputable def serverNext {d N : ℕ} (η : ℝ)
    (gradI : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xprev : EuclideanSpace ℝ (Fin d)) (K : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i, iterLocal η
    (((N : ℝ)⁻¹ • ∑ j, gradI j xprev) - gradI i xprev) (g i) xprev K

noncomputable def serverRandom {d N : ℕ} {Ω : Type*} (η : ℝ)
    (gradI : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : Ω → Fin N → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xprev : EuclideanSpace ℝ (Fin d)) (K : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  serverNext η gradI (G ω) xprev K

noncomputable def StrongConvexAssumption {d N : ℕ}
    (fi : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradI : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ : ℝ) : Prop :=
  0 ≤ μ ∧ ∀ i x y, inner ℝ (gradI i x) (y - x) ≤
    - (fi i x - fi i y + μ / 2 * ‖x - y‖ ^ 2)

noncomputable def claim_1 : Prop :=
  ∀ (d N K : ℕ) (Ω : Type) [MeasurableSpace Ω] (prob : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure prob]
    (fi : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradI : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (G : Ω → Fin N → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xprev : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (β δ σ η μ : ℝ),
    0 < N → 0 < K → 0 ≤ β → 0 ≤ δ → 0 ≤ σ →
    (∀ x, f x = (N : ℝ)⁻¹ * ∑ i, fi i x) →
    (∀ i, GradOf (fi i) (gradI i)) →
    GradOf f (fun x => (N : ℝ)⁻¹ • ∑ i, gradI i x) →
    (∃ (xs : Fin N → EuclideanSpace ℝ (Fin d))
      (A : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      (∀ i x y, inner ℝ (A i x) y = inner ℝ x (A i y)) ∧
      (∀ i x, fi i x - fi i (xs i) =
        (1 / 2) * inner ℝ (x - xs i) (A i (x - xs i))) ∧
      (∀ i, ‖A i - ((N : ℝ)⁻¹ • ∑ j, A j)‖ ≤ δ) ∧
      (∀ i v, -δ * ‖v‖ ^ 2 ≤ inner ℝ v (A i v))) →
    (∀ i x y, ‖gradI i x - gradI i y‖ ≤ β * ‖x - y‖) →
    (∀ i k x, MeasureTheory.Integrable (fun ω => G ω i k x) prob ∧
      (∫ ω, G ω i k x ∂prob) = gradI i x ∧
      (∫ ω, ‖G ω i k x - gradI i x‖ ^ 2 ∂prob) ≤ σ ^ 2) →
    η ≤ max (1 / (2 * δ * (K : ℝ))) (1 / β) →
    MeasureTheory.Integrable (fun ω => serverRandom η gradI G xprev K ω) prob →
    MeasureTheory.Integrable (fun ω => f (serverRandom η gradI G xprev K ω)) prob →
    ((∫ ω, f (serverRandom η gradI G xprev K ω) ∂prob) ≤
      f (∫ ω, serverRandom η gradI G xprev K ω ∂prob) +
        3 * (K : ℝ) * β * σ ^ 2 / (N : ℝ)) ∧
    (StrongConvexAssumption fi gradI μ →
      (∫ ω, f (serverRandom η gradI G xprev K ω) ∂prob) ≤
        f (∫ ω, serverRandom η gradI G xprev K ω ∂prob) +
          β * σ ^ 2 / (N : ℝ) *
            ∑ k ∈ Finset.Icc 1 K, (1 - μ * η) ^ (k - 1))

end Audit.A3673s23
