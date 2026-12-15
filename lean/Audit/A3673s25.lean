import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s25

noncomputable def avgFun {V : Type} [NormedAddCommGroup V] [Module ℝ V] (N : ℕ)
    (f : Fin N → V → ℝ) (x : V) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, f i x

noncomputable def avgVec {V ι : Type} [NormedAddCommGroup V] [Module ℝ V]
    [Fintype ι] (g : ι → V) : V :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, g i

noncomputable def avgGrad {V : Type} [NormedAddCommGroup V] [Module ℝ V] (N : ℕ)
    (grad : Fin N → V → V) (x : V) : V :=
  (N : ℝ)⁻¹ • ∑ i, grad i x

noncomputable def serverIter {V Ω : Type} [NormedAddCommGroup V] [Module ℝ V] (N : ℕ)
    (y : Fin N → ℕ → Ω → V) (k : ℕ) (ω : Ω) : V :=
  (N : ℝ)⁻¹ • ∑ i, y i k ω

def betaSmoothHyp {V ι : Type} [NormedAddCommGroup V] [Module ℝ V]
    (β : ℝ) (grad : ι → V → V) : Prop :=
  ∀ i x y, ‖grad i x - grad i y‖ ≤ β * ‖x - y‖

def strongConvHyp {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : ℝ) (f : ι → V → ℝ) (grad : ι → V → V) : Prop :=
  ∀ i x y, @Inner.inner ℝ V _ (grad i x) (y - x) ≤
    - (f i x - f i y + μ / 2 * ‖x - y‖ ^ 2)

def quadraticHyp {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fintype ι] (δ : ℝ) (f : ι → V → ℝ) (grad : ι → V → V) : Prop :=
  ∃ (A : ι → (V →L[ℝ] V)) (xopt : ι → V),
    (∀ i u v, @Inner.inner ℝ V _ u (A i v) = @Inner.inner ℝ V _ v (A i u)) ∧
    (∀ i x, f i x - f i (xopt i) =
      (1 / 2) * @Inner.inner ℝ V _ (x - xopt i) (A i (x - xopt i))) ∧
    (∀ i x, grad i x = A i (x - xopt i)) ∧
    (∀ i, ‖A i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, A j‖ ≤ δ) ∧
    (∀ i u, -(δ * ‖u‖ ^ 2) ≤ @Inner.inner ℝ V _ u (A i u))

def claim_1 : Prop :=
  ∀ (d : ℕ) (Ω : Type) [MeasurableSpace Ω]
    (prob : MeasureTheory.Measure Ω),
    prob Set.univ = 1 →
  ∀ (N K : ℕ), 0 < N → 0 < K →
  ∀ (β δ μ η σ : ℝ),
  ∀ (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (grad : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (g : Fin N → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)),
  ∀ (xstar : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin d))
    (xprevExp : EuclideanSpace ℝ (Fin d))
    (y : Fin N → ℕ → Ω → EuclideanSpace ℝ (Fin d)) (r : ℕ),
    betaSmoothHyp β grad →
    (∀ i x, (∫ ω, g i x ω ∂prob) = grad i x ∧
      (∫ ω, ‖g i x ω - grad i x‖ ^ 2 ∂prob) ≤ σ ^ 2) →
    quadraticHyp δ f grad →
    (μ = 0 ∨ (0 < μ ∧ strongConvHyp μ f grad)) →
    (∀ x, avgFun N f xstar ≤ avgFun N f x) →
    η ≤ 1 / (10 * β) →
    (δ = 0 ∨ η ≤ 1 / (21 * δ * K)) →
    (μ = 0 ∨ η ≤ 1 / (10 * μ * K)) →
    (∀ i ω, y i 0 ω = s) →
    (∀ i k ω, k < K →
      y i (k + 1) ω = y i k ω -
        η • (g i (y i k ω) ω + avgGrad N grad s - grad i s)) →
    let fbar : EuclideanSpace ℝ (Fin d) → ℝ := avgFun N f
    let gradbar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      avgGrad N grad
    let fstar : ℝ := fbar xstar
    let w : ℕ → ℝ := fun k => (1 - μ * η / 6) ^ (1 - (k : ℤ))
    (η / 6) * ∑ k ∈ Finset.Icc 1 K,
        w k * (∫ ω, ‖gradbar (serverIter N y k ω)‖ ^ 2 ∂prob) ≤
      (fbar xprevExp - fstar) -
        w K * (fbar (∫ ω, serverIter N y K ω ∂prob) - fstar) +
        ∑ k ∈ Finset.Icc 1 K, w k * 8 * η * σ ^ 2 / (N : ℝ)

end Audit.A3673s25
