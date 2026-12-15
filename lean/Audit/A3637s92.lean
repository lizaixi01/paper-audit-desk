import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s92

universe u v

/-- Pseudo-metric property for a function `d : X → X → ℝ`. -/
def IsPseudoMetric {X : Type u} (d : X → X → ℝ) : Prop :=
  (∀ x y : X, 0 ≤ d x y) ∧
  (∀ x : X, d x x = 0) ∧
  (∀ x y : X, d x y = d y x) ∧
  (∀ x y z : X, d x z ≤ d x y + d y z)

/-- Coarse equivalence between two (pseudo-)metric spaces, as in the paper:
a coarse embedding `f : X → Y` admitting a common `δ` and `ρ`, together with
an inverse `g : Y → X` such that the composites are uniformly close to the
identity maps. -/
def IsCoarseEquiv {X : Type u} {Y : Type v} (dX : X → X → ℝ) (dY : Y → Y → ℝ) :
    Prop :=
  ∃ (f : X → Y) (g : Y → X) (ρ δ : ℝ → ℝ) (C : ℝ),
    (∀ t : ℝ, 0 ≤ ρ t) ∧ Monotone ρ ∧
    (∀ t : ℝ, 0 ≤ δ t) ∧ Monotone δ ∧
    (Filter.Tendsto δ Filter.atTop Filter.atTop) ∧
    (∀ x y : X, dY (f x) (f y) ≤ ρ (dX x y)) ∧
    (∀ x y : X, δ (dX x y) ≤ dY (f x) (f y)) ∧
    (∀ u w : Y, dX (g u) (g w) ≤ ρ (dY u w)) ∧
    (∀ u w : Y, δ (dY u w) ≤ dX (g u) (g w)) ∧
    0 < C ∧
    (∀ x : X, dX x (g (f x)) ≤ C) ∧
    (∀ y : Y, dY y (f (g y)) ≤ C)

variable {Γ : Type u} [Group Γ] {M : Type v} [MulAction Γ M]

/-- The cut-off pseudo-metric on the universal cover:
`d(x,y) = ∑_{g,h ∈ Γ} c(g⁻¹x) c(h⁻¹y) d_Γ(g,h)`. -/
noncomputable def cutoffPseudoMetric (c : M → ℝ) (dΓ : Γ → Γ → ℝ) : M → M → ℝ :=
  fun x y => ∑' g : Γ, ∑' h : Γ, c (g⁻¹ • x) * c (h⁻¹ • y) * dΓ g h

/-- Universal cover equipped with the cut-off pseudo-metric is a
pseudo-metric space coarsely equivalent to `Γ` with a word metric. -/
def claim_1 : Prop :=
  ∀ {Γ : Type u} [Group Γ] {M : Type v} [MulAction Γ M]
    (c : M → ℝ) (dΓ : Γ → Γ → ℝ),
    (∀ x : M, 0 ≤ c x) →
    (∀ x : M, ∑' g : Γ, c (g • x) = 1) →
    IsPseudoMetric (cutoffPseudoMetric c dΓ) ∧
    IsCoarseEquiv (cutoffPseudoMetric c dΓ) dΓ

end Audit.A3637s92
