import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3914s7

noncomputable def subDim {n : ℕ} (X : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) X
noncomputable def distSub {n : ℕ} (X Y : Submodule (ZMod 2) (Fin n → ZMod 2)) : ℤ :=
  (subDim X : ℤ) + (subDim Y : ℤ) - 2 * (subDim (X ⊓ Y) : ℤ)
def IsLinearCode (n : ℕ) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) : Prop :=
  ⊥ ∈ C ∧ ∃ op : Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2) → Submodule (ZMod 2) (Fin n → ZMod 2),
    (∀ X ∈ C, ∀ Y ∈ C, op X Y ∈ C) ∧
    (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, op (op X Y) Z = op X (op Y Z)) ∧
    (∀ X ∈ C, ∀ Y ∈ C, op X Y = op Y X) ∧
    (∀ X ∈ C, op X ⊥ = X) ∧
    (∀ X ∈ C, ∀ Y ∈ C, op ⊥ Y = Y) ∧
    (∀ X ∈ C, op X X = ⊥) ∧
    (∀ X ∈ C, ∀ Y ∈ C, ∀ Z ∈ C, distSub X Y = distSub (op X Z) (op Y Z))
noncomputable def gramMat (n : ℕ) (C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2))) : Matrix C C ℝ :=
  Matrix.of (fun X Y => (2 : ℝ) ^ (-(distSub X.1 Y.1 : ℝ) / 2))
def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ C : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)),
    IsLinearCode n C → (Matrix.det (gramMat n C)) ≠ 0 → C.card ≤ 2 ^ n

end Audit.A3914s7
