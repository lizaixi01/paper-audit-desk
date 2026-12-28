import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3555s17

open MeasureTheory

universe u

def FiniteMeasureOn {V : Type u} [MeasurableSpace V] (μ : Measure V) : Prop :=
  μ Set.univ < ⊤

def IsNonAtomic {V : Type u} [MeasurableSpace V] (μ : Measure V) : Prop :=
  ∀ s : Set V, MeasurableSet s → 0 < μ s →
    ∃ t : Set V, MeasurableSet t ∧ t ⊆ s ∧ 0 < μ t ∧ μ t < μ s

def IsUniformHypergraph {V : Type u} (h : ℕ) (E : Set (Set V)) : Prop :=
  ∀ e, e ∈ E → Nat.card {v : V // v ∈ e} = h

def Homogeneous {V : Type u} (h : ℕ) (E : Set (Set V))
    (A : Fin h → Set V) : Prop :=
  (∀ x : Fin h → V, (∀ i : Fin h, x i ∈ A i) → Set.range x ∈ E) ∨
  (∀ x : Fin h → V, (∀ i : Fin h, x i ∈ A i) → Set.range x ∉ E)

def IsStructured {V : Type u} [MeasurableSpace V] (c : ℝ) (h : ℕ)
    (E : Set (Set V)) (μ : Measure V) : Prop :=
  ∀ S : Fin h → Set V,
    (∀ i : Fin h, MeasurableSet (S i)) →
    (∀ i j : Fin h, i ≠ j → Disjoint (S i) (S j)) →
    ∃ Y : Fin h → Set V,
      (∀ i : Fin h, MeasurableSet (Y i)) ∧
      (∀ i : Fin h, Y i ⊆ S i) ∧
      (∀ i : Fin h, ENNReal.ofReal c * μ (S i) ≤ μ (Y i)) ∧
      Homogeneous h E Y

def IsEqualMeasurePartition {V : Type u} [MeasurableSpace V]
    (μ : Measure V) (k : ℕ) (A : Fin k → Set V) : Prop :=
  (∀ i : Fin k, MeasurableSet (A i)) ∧
  (∀ i j : Fin k, i ≠ j → Disjoint (A i) (A j)) ∧
  (∀ v : V, ∃ i : Fin k, v ∈ A i) ∧
  (∀ i j : Fin k, μ (A i) = μ (A j))

def BadFractionAtMost {V : Type u} (h : ℕ) (E : Set (Set V))
    (ε : ℝ) (k : ℕ) (A : Fin k → Set V) : Prop :=
  ((Nat.card {idx : Fin h → Fin k //
      Function.Injective idx ∧
        ¬ Homogeneous h E (fun i : Fin h => A (idx i))} : ℝ) /
    (Nat.card {idx : Fin h → Fin k // Function.Injective idx} : ℝ)) ≤ ε

def claim_1 : Prop :=
  ∀ (c ε : ℝ), 0 < c → 0 < ε →
    ∀ (h : ℕ), 0 < h →
      ∃ K : ℕ, 1 ≤ K ∧
        ∀ (V : Type u) [MeasurableSpace V]
          (μ : Measure V) (E : Set (Set V)),
          FiniteMeasureOn μ →
          IsNonAtomic μ →
          IsUniformHypergraph h E →
          IsStructured c h E μ →
          ∀ (k : ℕ), K ≤ k →
            ∃ A : Fin k → Set V,
              IsEqualMeasurePartition μ k A ∧
              BadFractionAtMost h E ε k A

end Audit.A3555s17
