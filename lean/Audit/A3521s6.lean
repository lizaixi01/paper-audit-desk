import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s6

noncomputable def cD (D : ℕ) : ℝ :=
  ((3 : ℝ) / (Real.rpow 2 ((2 : ℝ) / 3))) *
    Real.rpow ((D : ℝ) - 1) ((2 : ℝ) / 3)

def IsSunflowerFree (D n : ℕ) (A : Finset (Fin n → ZMod D)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x ≠ y → x ≠ z → y ≠ z →
      ∃ i : Fin n,
        (x i = y i ∧ y i ≠ z i) ∨
        (x i = z i ∧ z i ≠ y i) ∨
        (y i = z i ∧ z i ≠ x i)

def claim_1 : Prop :=
  ∀ (D n : ℕ), 3 ≤ D →
    ∀ A : Finset (Fin n → ZMod D),
      IsSunflowerFree D n A →
        (A.card : ℝ) ≤ (3 : ℝ) * (cD D) ^ n

end Audit.A3521s6
