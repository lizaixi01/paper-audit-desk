import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4765s49

def intervalNorm {L : Type} [Lattice L] (a b : L) (P : L → L → L) : Prop :=
  (∀ x ∈ Set.Icc a b, P b x = x) ∧
  ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
    P x y ∈ Set.Icc a b ∧ P x y = P y x ∧
    ∀ z ∈ Set.Icc a b, (y ≤ z → P x y ≤ P x z) ∧ P (P x y) z = P x (P y z)

def claim_1 : Prop :=
  ∀ (I : Type) [LinearOrder I] (a b : I → ℝ) (P : I → ℝ → ℝ → ℝ),
    (∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) →
    (∀ i j, i ≠ j → Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j))) →
    (∀ i, intervalNorm (a i) (b i) (P i)) →
    ∃ T : ℝ → ℝ → ℝ, intervalNorm 0 1 T ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        (∀ i, x ∈ Set.Icc (a i) (b i) → y ∈ Set.Icc (a i) (b i) →
          let u := (x - a i) / (b i - a i)
          let v := (y - a i) / (b i - a i)
          u ∈ Set.Icc (a i) (b i) ∧ v ∈ Set.Icc (a i) (b i) ∧
          T x y = a i + (b i - a i) * P i u v) ∧
        ((¬ ∃ i, x ∈ Set.Icc (a i) (b i) ∧ y ∈ Set.Icc (a i) (b i)) → T x y = min x y)

end Audit.A4765s49
