import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s13

noncomputable def differenceSet {N : ℕ} (B : Set (Fin N → ZMod 3)) :
    Set (Fin N → ZMod 3) :=
  {x | ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ - b₂ = x}

def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (μ : ℝ), 0 < μ ∧ μ ≤ 1 →
      ∀ B : Set (Fin N → ZMod 3),
        B.Finite → B.Nonempty →
        (differenceSet B).ncard ≤ C * (N : ℝ) ^ (C * μ) * B.ncard →
        ∃ V : Submodule (ZMod 3) (Fin N → ZMod 3),
          B ⊆ ↑V ∧ (Module.finrank (ZMod 3) V : ℝ) ≤ (N : ℝ) ^ (C * μ)

end Audit.A3490s13
