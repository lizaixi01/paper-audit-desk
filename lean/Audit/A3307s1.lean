import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3307s1

def sumset (B C : Set ℕ+) : Set ℕ+ :=
  { n | ∃ b ∈ B, ∃ c ∈ C, b + c = n }

noncomputable def upperDensity (A : Set ℕ+) : ℝ :=
  Filter.limsup
    (fun N : ℕ+ => ((A ∩ Set.Icc (1 : ℕ+) N).ncard : ℝ) / ((N : ℕ) : ℝ))
    Filter.atTop

def claim_1 : Prop :=
  ∀ A : Set ℕ+, upperDensity A > 0 →
    ∃ B C : Set ℕ+, B.Infinite ∧ C.Infinite ∧ sumset B C ⊆ A

end Audit.A3307s1
