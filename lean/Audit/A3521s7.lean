import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3521s7

noncomputable def c_D (D : ℕ) : ℝ :=
  ((3 : ℝ) / Real.rpow (2 : ℝ) ((2 : ℝ) / (3 : ℝ))) *
    Real.rpow ((D : ℝ) - (1 : ℝ)) ((2 : ℝ) / (3 : ℝ))

def sunflower_free_ZD (D n : ℕ) (A : Set (Fin n → ZMod D)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    x ≠ y → x ≠ z → y ≠ z →
      ∃ i : Fin n,
        (x i = y i ∧ x i ≠ z i) ∨
        (x i = z i ∧ x i ≠ y i) ∨
        (y i = z i ∧ x i ≠ y i)

def claim_1 : Prop :=
  ∀ (D n : ℕ), 3 ≤ D →
    ∀ A : Set (Fin n → ZMod D),
      sunflower_free_ZD D n A →
        ∀ k : ℕ, 1 ≤ k →
          ((A.ncard : ℝ) ≤
              Real.rpow ((3 : ℝ) * (c_D D) ^ (n * k))
                ((1 : ℝ) / (k : ℝ))) ∧
            (Real.rpow ((3 : ℝ) * (c_D D) ^ (n * k))
                ((1 : ℝ) / (k : ℝ)) =
              Real.rpow (3 : ℝ) ((1 : ℝ) / (k : ℝ)) * (c_D D) ^ n)

end Audit.A3521s7
