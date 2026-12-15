import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s83

variable {X : Type} [PseudoMetricSpace X]

def BoundedFamily (Z : Set X) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ ⦃x : X⦄, x ∈ Z → ∀ ⦃y : X⦄, y ∈ Z → dist x y ≤ D

def DisjointAt (r : ℝ) {ι : Type} (pieces : ι → Set X) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃p : X⦄, p ∈ pieces i →
    ∀ ⦃q : X⦄, q ∈ pieces j → r ≤ dist p q

def CLevel : ℕ → Set X → Prop
  | 0, Z => BoundedFamily Z
  | n + 1, Z =>
      ∀ r : ℝ, 0 < r →
        ∃ (ι : Type) (pieces : ι → Set X) (color : ι → Fin 2),
          Z ⊆ ⋃ i, pieces i ∧
          (∀ i, CLevel n (pieces i)) ∧
          (∀ ⦃i j : ι⦄, i ≠ j → color i = color j → DisjointAt r pieces)

def HasFDC (Z : Set X) : Prop := ∃ n : ℕ, CLevel n Z

noncomputable def gromovProduct (x₀ x y : X) : ℝ :=
  (dist x x₀ + dist y x₀ - dist x y) / 2

def IsZeroHyperbolic : Prop :=
  ∃ x₀ : X, ∀ x y z : X,
    min (gromovProduct x₀ x y) (gromovProduct x₀ y z) ≤ gromovProduct x₀ x z

def claim_1 : Prop :=
  ∀ (Y : Type) [PseudoMetricSpace Y],
    IsZeroHyperbolic (X := Y) → HasFDC (X := Y) (Set.univ : Set Y)

end Audit.A3637s83
