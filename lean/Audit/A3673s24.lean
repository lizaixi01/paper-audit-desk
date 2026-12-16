import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s24

noncomputable def gradVec {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ f x)

noncomputable def hessOp {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (gradVec f) x

noncomputable def xiVal {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ) (xs xprev : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (K k : ℕ) (Y : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∫ ω, f (Y ω) ∂P) - f xs + δ * (1 + 1 / (K : ℝ)) ^ ((K : ℤ) - (k : ℤ)) * (∫ ω, ‖Y ω - xprev‖ ^ 2 ∂P)

noncomputable def xiTildeVal {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) (f : EuclideanSpace ℝ (Fin d) → ℝ) (xs xprev : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (K k : ℕ) (Y : Ω → EuclideanSpace ℝ (Fin d)) : ℝ :=
  f (∫ ω, Y ω ∂P) - f xs + δ * (1 + 1 / (K : ℝ)) ^ ((K : ℤ) - (k : ℤ)) * (∫ ω, ‖(∫ ω', Y ω' ∂P) - xprev‖ ^ 2 ∂P)

def claim_1 : Prop :=
  ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (N K : ℕ) (hN : 0 < N)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (fi : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (xs : EuclideanSpace ℝ (Fin d)) (xis : Fin N → EuclideanSpace ℝ (Fin d))
    (Ai : Fin N → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (β μ δ σ η : ℝ)
    (G : Fin N → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (xprev : ℕ → EuclideanSpace ℝ (Fin d))
    (Y : Fin N → ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)),
    (∀ x, f x = (N : ℝ)⁻¹ * ∑ i, fi i x) →
    (∀ x, f xs ≤ f x) →
    (∀ v, A v = (N : ℝ)⁻¹ • ∑ i, Ai i v) →
    (∀ i x y, inner ℝ (Ai i x) y = inner ℝ x (Ai i y)) →
    (∀ i x, fi i x - fi i (xis i) = (1 / 2) * inner ℝ (x - xis i) (Ai i (x - xis i))) →
    (∀ x, f x = (1 / 2) * inner ℝ (x - xs) (A (x - xs))) →
    (∀ i, ∀ x, (∫ ω, G i x ω ∂P) = gradVec (fi i) x ∧ (∫ ω, ‖G i x ω - gradVec (fi i) x‖ ^ 2 ∂P) ≤ σ ^ 2) →
    (∀ i x y, ‖gradVec (fi i) x - gradVec (fi i) y‖ ≤ β * ‖x - y‖) →
    (∀ i x, ‖hessOp (fi i) x - hessOp f x‖ ≤ δ) →
    (∀ i x v, -δ * ‖v‖ ^ 2 ≤ inner ℝ v ((hessOp (fi i) x) v)) →
    (∀ i r k ω, Y i r (k + 1) ω = Y i r k ω - η • (G i (Y i r k ω) ω + gradVec f (xprev r) - gradVec (fi i) (xprev r))) →
    η ≤ min (1 / (10 * β)) (min (1 / (22 * δ * (K : ℝ))) (1 / (μ * (K : ℝ)))) →
    ∀ i r k,
      xiVal P f xs (xprev r) δ K (k + 1) (Y i r (k + 1)) ≤
        (1 - μ * η / 6) * xiVal P f xs (xprev r) δ K k (Y i r k)
          - (η / 6) * (∫ ω, ‖gradVec f (Y i r k ω)‖ ^ 2 ∂P)
          + 7 * β * η ^ 2 * σ ^ 2 ∧
      xiTildeVal P f xs (xprev r) δ K (k + 1) (Y i r (k + 1)) ≤
        (1 - μ * η / 6) * xiTildeVal P f xs (xprev r) δ K k (Y i r k)
          - (η / 6) * ‖gradVec f (∫ ω, Y i r k ω ∂P)‖ ^ 2

end Audit.A3673s24
