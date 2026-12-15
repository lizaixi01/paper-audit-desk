import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3637s86

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (π : K) (hπ : π ≠ 0),
  let I := Fin n
  let isDiag (g : Matrix I I K) : Prop := ∀ i j, i ≠ j → g i j = 0
  let isUpperTri (g : Matrix I I K) : Prop := ∀ i j, j < i → g i j = 0
  let inD (g : Matrix I I K) : Prop :=
    isDiag g ∧ (∀ i, ∃ k : ℤ, g i i = π ^ k)
  let inU (g : Matrix I I K) : Prop :=
    isUpperTri g ∧ (∀ i, g i i = 1)
  let inT (g : Matrix I I K) : Prop := isUpperTri g
  -- D, U, T are subgroups of GL(n,K) and D normalizes U with T = DU
  (∀ g h, inD g → inD h → inD (g * h)) ∧
  (∀ g, inD g → inD g⁻¹) ∧
  (∀ g, IsUnit g → inD g → inD (1 : Matrix I I K)) ∧
  -- Actually, let me just state the key properties:
  -- D normalizes U
  (∀ g : Matrix I I K, inD g → ∀ h : Matrix I I K, inU h → ∃ h' : Matrix I I K, inU h' ∧ g * h * g⁻¹ = h') ∧
  -- T = DU (every upper triangular matrix is a product of an element of D and an element of U)
  (∀ g : Matrix I I K, IsUnit g → (inT g ↔ ∃ d u : Matrix I I K, inD d ∧ inU u ∧ g = d * u))

end Audit.A3637s86
