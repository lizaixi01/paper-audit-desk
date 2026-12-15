import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s93

open Set

/-- A net in a coarse metric manifold `M`: a metric subspace which is uniformly
discrete and coarsely dense in `M`. -/
def isNet (M : Type) [MetricSpace M] (G : Set M) : Prop :=
  (∃ c : ℝ, c > 0 ∧ ∀ x ∈ G, ∀ y ∈ G, x ≠ y → c ≤ dist x y) ∧
  (∃ C : ℝ, C > 0 ∧ ∀ x : M, ∃ y ∈ G, dist x y ≤ C)

/-- Distance function on a subset of `M`, induced from `M`. -/
def subDist {M : Type} [MetricSpace M] (G : Set M) : G → G → ℝ :=
  fun a b => dist (a : M) (b : M)

/-- Uniformly expansive map (with respect to given distance functions). -/
def uniformlyExpansive {X Y : Type} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∃ ρ : ℝ → ℝ, Monotone ρ ∧ ∀ x y : X, dY (f x) (f y) ≤ ρ (dX x y)

/-- Effectively proper map (with respect to given distance functions). -/
def effectivelyProper {X Y : Type} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∃ δ : ℝ → ℝ, Monotone δ ∧ (∀ B : ℝ, ∃ s : ℝ, ∀ t ≥ s, B ≤ δ t) ∧
    ∀ x y : X, δ (dX x y) ≤ dY (f x) (f y)

/-- Coarse embedding. -/
def coarseEmbedding {X Y : Type} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  uniformlyExpansive dX dY f ∧ effectivelyProper dX dY f

/-- Coarse equivalence: a coarse embedding with a coarse embedding inverse, the
compositions uniformly close to the identities. -/
def coarseEquivalence {X Y : Type} (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  coarseEmbedding dX dY f ∧
  ∃ g : Y → X, coarseEmbedding dY dX g ∧
    ∃ C : ℝ, C > 0 ∧ (∀ x : X, dX (g (f x)) x ≤ C) ∧ (∀ y : Y, dY (f (g y)) y ≤ C)

/-- Two spaces (with given distance functions) are coarsely equivalent. -/
def coarselyEquivalent {X Y : Type} (dX : X → X → ℝ) (dY : Y → Y → ℝ) : Prop :=
  ∃ f : X → Y, coarseEquivalence dX dY f

/-- Bounded geometry of a coarse metric manifold: there exists `r > 0` such that
for every `R > 0` there exists `N` with every ball of radius `R` covered by `N`
or fewer balls of radius `r`. -/
def boundedGeomManifold (M : Type) [MetricSpace M] : Prop :=
  ∃ r : ℝ, r > 0 ∧ ∀ R : ℝ, R > 0 → ∃ N : ℕ, ∀ x : M,
    ∃ s : Finset M, s.card ≤ N ∧
      ∀ y : M, dist y x ≤ R → ∃ z ∈ s, dist y z ≤ r

/-- Bounded geometry of a discrete metric space: for every `r > 0` there is an
`N` such that every ball of radius `r` contains at most `N` points. -/
def boundedGeomDiscrete {X : Type} (dX : X → X → ℝ) : Prop :=
  ∀ r : ℝ, r > 0 → ∃ N : ℕ, ∀ x : X, {y : X | dX x y ≤ r}.ncard ≤ N

def claim_1 : Prop :=
  ∀ (M : Type) [MetricSpace M] (G : Set M) (G' : Set M),
    isNet M G →
      coarseEquivalence (subDist G) dist (Subtype.val) ∧
      (isNet M G' → coarselyEquivalent (subDist G) (subDist G')) ∧
      (boundedGeomManifold M → boundedGeomDiscrete (subDist G))

end Audit.A3637s93
