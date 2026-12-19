import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s46

def intervalNorm {L : Type} [Lattice L] (a b : L) (P : L → L → L) : Prop :=
  (∀ x ∈ Set.Icc a b, P b x = x) ∧
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    P x y ∈ Set.Icc a b ∧ P x y = P y x ∧
    ∀ z ∈ Set.Icc a b, (y ≤ z → P x y ≤ P x z) ∧ P (P x y) z = P x (P y z)

def claim_1 : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L] (I : Type) [LinearOrder I]
    (a b : I → L) (P : I → L → L → L),
    (∀ i, a i ≤ b i) →
    (∀ i j, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) →
    (∀ i, intervalNorm (a i) (b i) (P i)) →
    ∃! T : L → L → L, ∀ x y : L,
      (∀ i, x ∈ Set.Icc (a i) (b i) → y ∈ Set.Icc (a i) (b i) → T x y = P i x y) ∧
      ((¬ ∃ i, x ∈ Set.Icc (a i) (b i) ∧ y ∈ Set.Icc (a i) (b i)) → T x y = x ⊓ y)

end Audit.A4765s46
