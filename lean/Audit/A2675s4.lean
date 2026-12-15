import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2675s4

def claim_1 : Prop :=
  ∃ (c : ℝ) (φ₁ φ₂ φ₃ φ₄ : ℝ → ℝ),
    0 < c ∧
    ContDiffOn ℝ 4 φ₁ (Set.Icc 0 1) ∧
    ContDiffOn ℝ 4 φ₂ (Set.Icc 0 1) ∧
    ContDiffOn ℝ 4 φ₃ (Set.Icc 0 1) ∧
    ContDiffOn ℝ 4 φ₄ (Set.Icc 0 1) ∧
    (∀ t : ℝ, φ₁ t = t) ∧
    (∀ t : ℝ, φ₂ t = t ^ 2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, c < |iteratedDerivWithin 2 φ₃ (Set.Icc 0 1) t|) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      c < |(iteratedDerivWithin 3 φ₃ (Set.Icc 0 1) s) *
             (iteratedDerivWithin 4 φ₄ (Set.Icc 0 1) t) -
           (iteratedDerivWithin 4 φ₃ (Set.Icc 0 1) t) *
             (iteratedDerivWithin 3 φ₄ (Set.Icc 0 1) s)|) ∧
    (∀ ts : Fin 4 → ℝ, (∀ i, ts i ∈ Set.Icc (0 : ℝ) 1) →
      Matrix.det (Matrix.of fun i j : Fin 4 =>
        iteratedDerivWithin (j.val + 1)
          (match i.val with
           | 0 => φ₁
           | 1 => φ₂
           | 2 => φ₃
           | _ => φ₄)
          (Set.Icc 0 1) (ts j)) ≠ 0)

end Audit.A2675s4
