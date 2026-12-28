import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s20

open MeasureTheory

def PairwiseDisjointFamily {V : Type} {h : ℕ} (A : Fin h → Set V) : Prop :=
  ∀ i j : Fin h, i ≠ j → ∀ v : V, v ∈ A i → v ∈ A j → False

def HUniform {V : Type} (h : ℕ) (E : Set (Set V)) : Prop :=
  ∀ e : Set V, e ∈ E → Set.Finite e ∧ Set.ncard e = h

def EdgeTupleSet {V : Type} (h : ℕ) (E : Set (Set V)) : Set (Fin h → V) :=
  {x : Fin h → V | Set.range x ∈ E}

def EdgeTuplesMeasurable {V : Type} [MeasurableSpace V] (h : ℕ) (E : Set (Set V)) : Prop :=
  MeasurableSet (EdgeTupleSet h E)

def Homogeneous {V : Type} (h : ℕ) (E : Set (Set V)) (A : Fin h → Set V) : Prop :=
  PairwiseDisjointFamily A ∧
    ((∀ x : Fin h → V, (∀ i : Fin h, x i ∈ A i) → Set.range x ∈ E) ∨
      (∀ x : Fin h → V, (∀ i : Fin h, x i ∈ A i) → Set.range x ∉ E))

def MeasurableFamily {V : Type} [MeasurableSpace V] {h : ℕ}
    (A : Fin h → Set V) : Prop :=
  ∀ i : Fin h, MeasurableSet (A i)

def Structured {V : Type} [MeasurableSpace V] (h : ℕ) (μ : Measure V)
    (E : Set (Set V)) (c : ℝ) : Prop :=
  ∀ S : Fin h → Set V,
    MeasurableFamily S →
    PairwiseDisjointFamily S →
    ∃ Y : Fin h → Set V,
      MeasurableFamily Y ∧
      (∀ i : Fin h, Y i ⊆ S i) ∧
      (∀ i : Fin h, ENNReal.ofReal c * μ (S i) ≤ μ (Y i)) ∧
      Homogeneous h E Y

def IsMeasureAtom {V : Type} [MeasurableSpace V] (μ : Measure V) (A : Set V) : Prop :=
  MeasurableSet A ∧ μ A ≠ 0 ∧
    ∀ B : Set V, MeasurableSet B → B ⊆ A → (μ B = 0 ∨ μ B = μ A)

def NonAtomicMeasure {V : Type} [MeasurableSpace V] (μ : Measure V) : Prop :=
  ∀ A : Set V, ¬ IsMeasureAtom μ A

def CompletePartiteEdges {V : Type} (h : ℕ) (A : Fin h → Set V) : Set (Set V) :=
  {e : Set V | ∃ x : Fin h → V,
    Function.Injective x ∧ (∀ i : Fin h, x i ∈ A i) ∧ e = Set.range x}

def HypergraphUnion {V : Type} (h : ℕ) (C : Set (Fin h → Set V)) : Set (Set V) :=
  {e : Set V | ∃ A : Fin h → Set V, A ∈ C ∧ e ∈ CompletePartiteEdges h A}

noncomputable def HypergraphMeasure {V : Type} [MeasurableSpace V] (h : ℕ)
    (μ : Measure V) (E : Set (Set V)) : ENNReal :=
  (Measure.pi (fun _ : Fin h => μ)) (EdgeTupleSet h E)

def DensityAtLeast {V : Type} [MeasurableSpace V] (h : ℕ) (μ : Measure V)
    (E : Set (Set V)) (δ : ℝ) : Prop :=
  ENNReal.ofReal δ * (μ Set.univ) ^ h ≤ HypergraphMeasure h μ E

def claim_1 : Prop :=
  ∀ (h : ℕ), 0 < h →
    ∀ (c ε : ℝ), 0 < c → 0 < ε →
      ∃ L : ℕ,
        ∀ (V : Type) [MeasurableSpace V] (E : Set (Set V)) (μ : Measure V),
          HUniform h E →
          EdgeTuplesMeasurable h E →
          0 < μ Set.univ →
          μ Set.univ < ⊤ →
          NonAtomicMeasure μ →
          Structured h μ E c →
          ∃ C : Set (Fin h → Set V),
            Set.Finite C ∧
            Set.ncard C ≤ L ∧
            (∀ A : Fin h → Set V, A ∈ C → Homogeneous h E A) ∧
            EdgeTuplesMeasurable h (HypergraphUnion h C) ∧
            DensityAtLeast h μ (HypergraphUnion h C) (1 - ε)

end Audit.A3555s20
