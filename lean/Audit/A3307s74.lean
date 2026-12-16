import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s74

def posUpperDensity (A : Set ℕ) : Prop :=
  0 < Filter.limsup (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ)) Filter.atTop

def leathSet : Set ℕ :=
  {k : ℕ | ∃ n : ℕ, 1 ≤ n ∧ 4 ^ n ≤ k ∧ 2 * k ≤ 3 * 4 ^ n}

def claim_1 : Prop :=
  (¬ ∀ A : Set ℕ, posUpperDensity A →
    ∃ t : ℕ, ∃ B : Set ℕ, B.Infinite ∧ ∀ b₁ ∈ B, ∀ b₂ ∈ B, t + b₁ + b₂ ∈ A)
  ∧ posUpperDensity leathSet
  ∧ ∀ t : ℕ, ∀ B : Set ℕ, B.Infinite →
    ∃ b₁ ∈ B, ∃ b₂ ∈ B, t + b₁ + b₂ ∉ leathSet

end Audit.A3307s74
