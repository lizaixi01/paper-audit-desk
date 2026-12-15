import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3043s2

noncomputable def f (b h x : ℝ) : ℝ :=
  Real.exp (2 * Real.pi * h * x) / (2 * Real.cosh (Real.pi * b * x))

noncomputable def J (L : ℕ) (b h : ℝ) (x : Fin L → ℝ) : ℝ :=
  ∫ t : ℝ, ∏ i : Fin L, f b h (x i + t)

def claim_1 : Prop :=
  ∀ (L : ℕ), 0 < L →
    ∀ (b h : ℝ), 0 < b →
      ∀ x : Fin L → ℝ,
        J L b h x =
          (1 / ((2 : ℝ) ^ L * b *
            Real.sin (Real.pi * L * (1 / 2 - h / b)))) *
            ∑ j : Fin L,
              ∏ k ∈ Finset.univ.erase j,
                Real.exp (2 * Real.pi * h * (x k - x j)) /
                  Real.sinh (Real.pi * b * (x k - x j))

end Audit.A3043s2
