import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s24

structure MetricFamily where
  ι : Type
  count : Countable ι
  space : ι → Type
  ms : ∀ i, MetricSpace (space i)

def fd (F : MetricFamily) (i : F.ι) (x y : F.space i) : ℝ :=
  @dist _ (F.ms i).toPseudoMetricSpace.toDist x y

def BoundedFamily (F : MetricFamily) : Prop :=
  ∃ D : ℝ, ∀ i : F.ι, ∀ x y : F.space i, fd F i x y ≤ D

def RDisjoint {α : Type} [MetricSpace α] (r : ℝ) (s : ℕ → Set α) : Prop :=
  ∀ i j : ℕ, i ≠ j → ∀ x ∈ s i, ∀ y ∈ s j, r ≤ dist x y

def RDecomp (r : ℝ) (X Y : MetricFamily) : Prop :=
  ∀ k : X.ι,
    ∃ (X0 X1 : Set (X.space k)) (s0 s1 : ℕ → Set (X.space k)),
      (Set.univ : Set (X.space k)) = X0 ∪ X1 ∧
      X0 = ⋃ j : ℕ, s0 j ∧ X1 = ⋃ j : ℕ, s1 j ∧
      (∀ t : ℕ, ∃ i : Y.ι, ∃ e : s0 t ≃ Y.space i,
        ∀ x y : s0 t, fd Y i (e x) (e y) = fd X k x.val y.val) ∧
      (∀ t : ℕ, ∃ i : Y.ι, ∃ e : s1 t ≃ Y.space i,
        ∀ x y : s1 t, fd Y i (e x) (e y) = fd X k x.val y.val) ∧
      (∀ t u : ℕ, t ≠ u → ∀ x ∈ s0 t, ∀ y ∈ s0 u, r ≤ fd X k x y) ∧
      (∀ t u : ℕ, t ≠ u → ∀ x ∈ s1 t, ∀ y ∈ s1 u, r ≤ fd X k x y)

def DecomposesOver (A : MetricFamily → Prop) (X : MetricFamily) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ Y : MetricFamily, A Y ∧ RDecomp r X Y

def StableUnderDecomp (A : MetricFamily → Prop) : Prop :=
  ∀ X : MetricFamily, DecomposesOver A X → A X

def HasFDC (X : MetricFamily) : Prop :=
  ∀ A : MetricFamily → Prop,
    (∀ F : MetricFamily, BoundedFamily F → A F) →
    StableUnderDecomp A → A X

def Clevel : ℕ → MetricFamily → Prop
  | 0 => BoundedFamily
  | (n + 1) => DecomposesOver (Clevel n)

def Cfin (X : MetricFamily) : Prop :=
  ∃ n : ℕ, Clevel n X

def HasFinAsymDim (α : Type) [MetricSpace α] : Prop :=
  ∃ d : ℕ, ∀ r : ℝ, 0 < r →
    ∃ s : Fin (d + 1) → ℕ → Set α,
      (Set.univ : Set α) = ⋃ i : Fin (d + 1), ⋃ j : ℕ, s i j ∧
      (∀ i : Fin (d + 1), RDisjoint r (s i)) ∧
      (∃ D : ℝ, ∀ i : Fin (d + 1), ∀ j : ℕ,
        ∀ x ∈ s i j, ∀ y ∈ s i j, dist x y ≤ D)

def singleFamily (α : Type) [MetricSpace α] : MetricFamily where
  ι := PUnit
  count := inferInstance
  space := fun _ => α
  ms := fun _ => inferInstance

def claim_1 : Prop :=
  ∀ (α : Type) [MetricSpace α],
    (HasFinAsymDim α ↔ Cfin (singleFamily α)) ∧
    (HasFinAsymDim α → HasFDC (singleFamily α))

end Audit.A3637s24
