import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3490s13

def additivelyClosed (N : ℕ) (μ : ℝ) (B : Finset (Fin N → ZMod 3)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (((B ×ˢ B).image (fun p => p.1 - p.2)).card : ℝ) ≤
      (N : ℝ) ^ (C * μ) * (B.card : ℝ)

def claim_1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ) (μ : ℝ) (B : Finset (Fin N → ZMod 3)),
      0 ≤ μ → additivelyClosed N μ B →
      ∃ H : Submodule (ZMod 3) (Fin N → ZMod 3),
        Submodule.span (ZMod 3) (B : Set (Fin N → ZMod 3)) ≤ H ∧
        (Module.finrank (ZMod 3) H : ℝ) ≤ (N : ℝ) ^ (C * μ)

end Audit.A3490s13
