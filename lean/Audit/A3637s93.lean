import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s93

def UniformlyExpansiveMap {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∃ ρ : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 ≤ ρ t) ∧ MonotoneOn ρ (Set.Ici 0) ∧ ∀ x y : X, dist (f x) (f y) ≤ ρ (dist x y)

def EffectivelyProperMap {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∃ δ : ℝ → ℝ, (∀ t : ℝ, 0 ≤ t → 0 ≤ δ t) ∧ MonotoneOn δ (Set.Ici 0) ∧ (∀ s : ℝ, ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → δ t ≤ s → t ≤ B) ∧ ∀ x y : X, δ (dist x y) ≤ dist (f x) (f y)

def CoarseEmbeddingMap {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  UniformlyExpansiveMap f ∧ EffectivelyProperMap f

def CoarseEquivalenceMap {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (f : X → Y) : Prop :=
  ∃ g : Y → X, CoarseEmbeddingMap f ∧ CoarseEmbeddingMap g ∧ ∃ C : ℝ, 0 < C ∧ (∀ x : X, dist x (g (f x)) ≤ C) ∧ ∀ y : Y, dist y (f (g y)) ≤ C

def CoarselyEquivalentSpaces (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : Prop :=
  ∃ f : X → Y, CoarseEquivalenceMap f

def UniformlyDiscreteSet {M : Type*} [PseudoMetricSpace M] (Γ : Set M) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Γ, ∀ y ∈ Γ, x ≠ y → ε ≤ dist x y

def CoarselyDenseSet {M : Type*} [PseudoMetricSpace M] (Γ : Set M) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : M, ∃ y ∈ Γ, dist x y < C

def IsNet {M : Type*} [PseudoMetricSpace M] (Γ : Set M) : Prop :=
  UniformlyDiscreteSet Γ ∧ CoarselyDenseSet Γ

def HasBoundedGeometryAsCoarseMetricManifold (M : Type*) [PseudoMetricSpace M] : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, 0 < R → ∃ N : ℕ, ∀ x : M, ∃ T : Finset M, T.card ≤ N ∧ Metric.ball x R ⊆ ⋃ y ∈ (T : Set M), Metric.ball y r

def HasBoundedGeometryAsDiscreteMetricSpace (α : Type*) [PseudoMetricSpace α] : Prop :=
  ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ x : α, (Metric.ball x r).Finite ∧ (Metric.ball x r).ncard ≤ N

def IsCoarseMetricManifold (M : Type*) [TopologicalSpace M] [PseudoMetricSpace M] : Prop :=
  Continuous (fun p : M × M => dist p.1 p.2) ∧ (∀ x : M, ∀ r : ℝ, 0 ≤ r → TotallyBounded (Metric.ball x r)) ∧ ∃ n : ℕ, Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)

def claim_1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [PseudoMetricSpace M], IsCoarseMetricManifold M → HasBoundedGeometryAsCoarseMetricManifold M → ∀ Γ₁ Γ₂ : Set M, IsNet Γ₁ → IsNet Γ₂ → CoarseEquivalenceMap (Subtype.val : Γ₁ → M) ∧ CoarseEquivalenceMap (Subtype.val : Γ₂ → M) ∧ CoarselyEquivalentSpaces Γ₁ Γ₂ ∧ HasBoundedGeometryAsDiscreteMetricSpace Γ₁ ∧ HasBoundedGeometryAsDiscreteMetricSpace Γ₂

end Audit.A3637s93
