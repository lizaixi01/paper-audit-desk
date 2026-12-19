import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8006

open Set

universe u v

/-- The Borel hierarchy of a topological space. -/
inductive Sigma0 {X : Type u} [TopologicalSpace X] : Ordinal.{0} → Set X → Prop
  | basic {U : Set X} (hU : IsOpen U) : Sigma0 (1 : Ordinal) U
  | union {α : Ordinal.{0}} (hα : 1 < α) (B B' : ℕ → Set X) (β : ℕ → Ordinal.{0})
      (hβ : ∀ i, β i < α) (hB : ∀ i, Sigma0 (β i) (B i)) (hB' : ∀ i, Sigma0 (β i) (B' i)) :
      Sigma0 α (⋃ i, (B i \ B' i))

/-- The dual class of the Borel hierarchy. -/
def Pi0 {X : Type u} [TopologicalSpace X] (α : Ordinal.{0}) (A : Set X) : Prop :=
  Sigma0 α Aᶜ

/-- The ambiguous class of the Borel hierarchy. -/
def Delta0 {X : Type u} [TopologicalSpace X] (α : Ordinal.{0}) (A : Set X) : Prop :=
  Sigma0 α A ∧ Pi0 α A

/-- The Borel subsets of a topological space. -/
def IsBorelSet {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ α : Ordinal.{0}, α < Ordinal.omega 1 ∧ Sigma0 α A

/-- Countable unions of closed sets. -/
def IsFsigma {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ C : ℕ → Set X, (∀ i, IsClosed (C i)) ∧ A = ⋃ i, C i

/-- A quasi-metric as defined in the paper. -/
structure QuasiMetric (X : Type u) where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  eq_iff : ∀ x y, x = y ↔ d x y = 0 ∧ d y x = 0
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- Basic open balls of a quasi-metric. -/
def QuasiMetric.ball {X : Type u} (d : QuasiMetric X) (x : X) (ε : ℝ) : Set X :=
  {y | d.d x y < ε}

/-- The topology induced by a quasi-metric. -/
def QuasiMetric.toTopologicalSpace {X : Type u} (d : QuasiMetric X) : TopologicalSpace X :=
  TopologicalSpace.generateFrom {U : Set X | ∃ x ε, 0 < ε ∧ U = d.ball x ε}

/-- The symmetrized distance. -/
def QuasiMetric.hat {X : Type u} (d : QuasiMetric X) (x y : X) : ℝ :=
  max (d.d x y) (d.d y x)

/-- Basic open balls of the symmetrized metric. -/
def QuasiMetric.hatBall {X : Type u} (d : QuasiMetric X) (x : X) (ε : ℝ) : Set X :=
  {y | d.hat x y < ε}

/-- The metric topology of the symmetrized distance. -/
def QuasiMetric.hatTopology {X : Type u} (d : QuasiMetric X) : TopologicalSpace X :=
  TopologicalSpace.generateFrom {U : Set X | ∃ x ε, 0 < ε ∧ U = d.hatBall x ε}

/-- Cauchy sequences for a quasi-metric. -/
def QuasiMetric.Cauchy {X : Type u} (d : QuasiMetric X) (x : ℕ → X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ m n : ℕ, n0 ≤ n → n ≤ m → d.d (x n) (x m) < ε

/-- Convergence in the metric topology of the symmetrized distance. -/
def QuasiMetric.Converges {X : Type u} (d : QuasiMetric X) (x : ℕ → X) (z : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → d.hat (x n) z < ε

/-- Smyth-completeness of a quasi-metric. -/
def QuasiMetric.Complete {X : Type u} (d : QuasiMetric X) : Prop :=
  ∀ x : ℕ → X, d.Cauchy x → ∃ z : X, d.Converges x z

/-- Completely quasi-metrizable spaces. -/
def CompletelyQuasiMetrizable (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ d : QuasiMetric X, d.Complete ∧ d.toTopologicalSpace = ‹TopologicalSpace X›

/-- Quasi-Polish spaces. -/
def IsQuasiPolish (X : Type u) [TopologicalSpace X] : Prop :=
  SecondCountableTopology X ∧ CompletelyQuasiMetrizable X

/-- Partial functions. -/
structure PartialMap (X : Type u) (Y : Type v) where
  dom : Set X
  toFun : dom → Y

/-- The image of a set under a function defined on a subset. -/
def PartialMap.image {X : Type u} {Y : Type v} (f : PartialMap X Y) (V : Set X) : Set Y :=
  {y : Y | ∃ (x : X) (hx : x ∈ f.dom), x ∈ V ∧ f.toFun ⟨x, hx⟩ = y}

/-- The set Q(f) of points where a function defined on a subset is quasi-continuous at a given scale. -/
def Qfun {X : Type u} {Y : Type v} (d : QuasiMetric X) (d' : QuasiMetric Y)
    (f : PartialMap X Y) (ε : ℝ) : Set X :=
  {x : X | ∀ U : Set X, @IsOpen X d.toTopologicalSpace U → x ∈ U →
    ∃ V : Set X, @IsOpen X d.toTopologicalSpace V ∧ x ∈ V ∧ V ⊆ U ∧
      (∃ y : Y, y ∈ f.image V ∧ ∀ (z : X) (hz : z ∈ f.dom), z ∈ V → d'.d y (f.toFun ⟨z, hz⟩) < ε)}

/-- The set Q(f), the intersection of the sets Q(f, 2^{-n}). -/
noncomputable def QfunAll {X : Type u} {Y : Type v} (d : QuasiMetric X) (d' : QuasiMetric Y)
    (f : PartialMap X Y) : Set X :=
  ⋂ n : ℕ, Qfun d d' f ((2 : ℝ) ^ (-(n : ℤ)))
/-- Theorem 3.4 -/
def claim_12 : Prop :=
  ∀ (X : Type u) (d : QuasiMetric X), @SecondCountableTopology X d.toTopologicalSpace →
    (∀ U : Set X, @IsOpen X d.hatTopology U → @Sigma0 X d.toTopologicalSpace (2 : Ordinal) U) ∧
    (∀ (α : Ordinal.{0}), Ordinal.omega0 ≤ α → α < Ordinal.omega 1 →
      {A : Set X | @Sigma0 X d.toTopologicalSpace α A} = {A : Set X | @Sigma0 X d.hatTopology α A}) ∧
    (∀ A : Set X, @IsBorelSet X d.toTopologicalSpace A ↔ @IsBorelSet X d.hatTopology A)

/-- Theorem 4.4 -/
def claim_14 : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], IsQuasiPolish X → ¬ Countable X →
    ¬ ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < Ordinal.omega 1 ∧
      ({A : Set X | Sigma0 α A} = {A : Set X | Pi0 α A})

end Audit.A8006
