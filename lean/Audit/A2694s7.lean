import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2694s7

def cube (d : ℕ) (x : Fin d → ℝ) : Set (Fin d → ℝ) :=
  { y | ∀ i : Fin d, x i ≤ y i ∧ y i < x i + 1 }

def cubesDisjoint (d : ℕ) (x y : Fin d → ℝ) : Prop :=
  ∀ z : Fin d → ℝ, ¬ (z ∈ cube d x ∧ z ∈ cube d y)

def facesharing (d : ℕ) (x y : Fin d → ℝ) : Prop :=
  cubesDisjoint d x y ∧
  ∃ i : Fin d,
    (x i = y i + 1 ∨ y i = x i + 1) ∧
    ∀ j : Fin d, j ≠ i → x j = y j

def cubeTiling (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → cubesDisjoint d x y) ∧
  (∀ z : Fin d → ℝ, ∃ x ∈ T, z ∈ cube d x)

def faceshareFreeTiling (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  cubeTiling d T ∧
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ facesharing d x y

def periodic (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  ∀ t ∈ T, ∀ z : Fin d → ℤ,
    (fun i : Fin d => t i + (2 : ℝ) * ((z i : ℤ) : ℝ)) ∈ T

def faceshareFreePeriodicTiling (d : ℕ) (T : Set (Fin d → ℝ)) : Prop :=
  faceshareFreeTiling d T ∧ periodic d T

def kellerAdj (d s : ℕ)
    (u v : Fin d → Fin (2 * s)) : Prop :=
  (∃ i : Fin d,
    ((u i : ℕ) + s = (v i : ℕ) ∨ (v i : ℕ) + s = (u i : ℕ))) ∧
  (∃ i j : Fin d, i ≠ j ∧ u i ≠ v i ∧ u j ≠ v j)

def hasCliqueOfSize (d s m : ℕ) : Prop :=
  ∃ K : Finset (Fin d → Fin (2 * s)),
    K.card = m ∧
    ∀ u ∈ K, ∀ v ∈ K, u ≠ v → kellerAdj d s u v

def kellerConjectureInDimension (d : ℕ) : Prop :=
  ¬ ∃ T : Set (Fin d → ℝ), faceshareFreeTiling d T

def claim_1 : Prop :=
  (∀ d : ℕ, 1 ≤ d →
    ((∃ T : Set (Fin d → ℝ), faceshareFreePeriodicTiling d T) ↔
      hasCliqueOfSize d (2 ^ (d - 1)) (2 ^ d))) ∧
  (kellerConjectureInDimension 7 ↔ ¬ hasCliqueOfSize 7 64 128)

end Audit.A2694s7
