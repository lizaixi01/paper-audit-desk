import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s9

def indicatorVector {n : ℕ} (A : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ A)

def pairwiseMeetEqual {n : ℕ} (A B C : Finset (Fin n)) : Prop :=
  A ∩ B = A ∩ C ∧ A ∩ C = B ∩ C

def IsSunflowerFree3 {n : ℕ} (F : Set (Finset (Fin n))) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
    A ≠ B → A ≠ C → B ≠ C → ¬ pairwiseMeetEqual A B C

def indicatorFamily {n : ℕ} (F : Set (Finset (Fin n))) : Set (Fin n → Bool) :=
  {x | ∃ A ∈ F, x = indicatorVector A}

def HasCoordinateWithTwoOnesAndOneZero {n : ℕ} (x y z : Fin n → Bool) : Prop :=
  ∃ i : Fin n,
    (x i = false ∧ y i = true ∧ z i = true) ∨
    (y i = false ∧ x i = true ∧ z i = true) ∨
    (z i = false ∧ x i = true ∧ y i = true)

def claim_1 : Prop :=
  ∀ (n : ℕ) (F : Set (Finset (Fin n))),
    IsSunflowerFree3 F →
      ∀ x y z : Fin n → Bool,
        x ∈ indicatorFamily F →
        y ∈ indicatorFamily F →
        z ∈ indicatorFamily F →
        x ≠ y → x ≠ z → y ≠ z →
        HasCoordinateWithTwoOnesAndOneZero x y z

end Audit.A3521s9
