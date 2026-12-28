import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s21

open MeasureTheory

structure Hypergraph (V : Type) (h : ℕ) where
  edges : Set (Set V)
  uniform : ∀ e : Set V, e ∈ edges → Set.Finite e ∧ Set.ncard e = h

def EdgeTupleSet {V : Type} {h : ℕ} (G : Hypergraph V h) : Set (Fin h → V) :=
  {x : Fin h → V | Set.range x ∈ G.edges}

def IsFiniteMeasureOn {V : Type} [MeasurableSpace V] (μ : Measure V) : Prop :=
  μ Set.univ < ⊤

def IsNonAtomicMeasure {V : Type} [MeasurableSpace V] (μ : Measure V) : Prop :=
  ∀ A : Set V, MeasurableSet A → 0 < μ A →
    ∃ B : Set V, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < μ A

noncomputable def measureReal {V : Type} [MeasurableSpace V]
    (μ : Measure V) (s : Set V) : ℝ :=
  ENNReal.toReal (μ s)

noncomputable def tupleMeasure {V : Type} [MeasurableSpace V]
    (h : ℕ) (μ : Measure V) : Measure (Fin h → V) :=
  Measure.pi (fun _ : Fin h => μ)

def Homogeneous {V : Type} {h : ℕ} (G : Hypergraph V h)
    (A : Fin h → Set V) : Prop :=
  Pairwise (fun i j : Fin h => Disjoint (A i) (A j)) ∧
    ((∀ x : Fin h → V, (∀ i : Fin h, x i ∈ A i) → Set.range x ∈ G.edges) ∨
     (∀ x : Fin h → V, (∀ i : Fin h, x i ∈ A i) → Set.range x ∉ G.edges))

noncomputable def Structured {V : Type} [MeasurableSpace V] {h : ℕ}
    (G : Hypergraph V h) (μ : Measure V) (c : ℝ) : Prop :=
  ∀ S : Fin h → Set V,
    (∀ i : Fin h, MeasurableSet (S i)) →
    Pairwise (fun i j : Fin h => Disjoint (S i) (S j)) →
      ∃ Y : Fin h → Set V,
        (∀ i : Fin h, MeasurableSet (Y i) ∧ Y i ⊆ S i) ∧
        (∀ i : Fin h, c * measureReal μ (S i) ≤ measureReal μ (Y i)) ∧
        Homogeneous G Y

def IsPartition {V : Type} [MeasurableSpace V] {k : ℕ}
    (P : Fin k → Set V) : Prop :=
  (∀ i : Fin k, MeasurableSet (P i)) ∧
    (∀ i : Fin k, ∃ x : V, x ∈ P i) ∧
    Pairwise (fun i j : Fin k => Disjoint (P i) (P j)) ∧
    (∀ x : V, ∃ i : Fin k, x ∈ P i)

def PartitionTupleEdge {V : Type} {h : ℕ} (G : Hypergraph V h)
    {k : ℕ} (P : Fin k → Set V) (x : Fin h → V) : Prop :=
  ∃ idx : Fin h → Fin k,
    Function.Injective idx ∧
    (∀ j : Fin h, x j ∈ P (idx j)) ∧
    Homogeneous G (fun j : Fin h => P (idx j))

def PartitionEdgeTupleSet {V : Type} {h : ℕ} (G : Hypergraph V h)
    {k : ℕ} (P : Fin k → Set V) : Set (Fin h → V) :=
  {x : Fin h → V | PartitionTupleEdge G P x}

noncomputable def partitionDensity {V : Type} [MeasurableSpace V] {h : ℕ}
    (G : Hypergraph V h) (μ : Measure V) {k : ℕ} (P : Fin k → Set V) : ℝ :=
  measureReal (tupleMeasure h μ) (PartitionEdgeTupleSet G P) /
    (measureReal μ Set.univ) ^ h

noncomputable def claim_1 : Prop :=
  ∀ (c ε : ℝ), 0 < c → 0 < ε →
    ∀ (h : ℕ), 0 < h →
      ∃ M : ℕ, 0 < M ∧
        ∀ (V : Type) [MeasurableSpace V]
          (G : Hypergraph V h) (μ : Measure V),
          IsFiniteMeasureOn μ →
          IsNonAtomicMeasure μ →
          0 < measureReal μ Set.univ →
          MeasurableSet (EdgeTupleSet G) →
          Structured G μ c →
            ∃ k : ℕ, 0 < k ∧ k ≤ M ∧
              ∃ P : Fin k → Set V,
                IsPartition P ∧
                MeasurableSet (PartitionEdgeTupleSet G P) ∧
                partitionDensity G μ P ≥ 1 - ε

end Audit.A3555s21
