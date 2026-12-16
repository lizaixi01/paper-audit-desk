import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2675s4

def claim_1 : Prop :=
  ∃ (φ : Fin 4 → ℝ → ℝ) (c : ℝ),
    0 < c ∧
    (∀ j, ContDiffOn ℝ ⊤ (φ j) (Set.Icc (0 : ℝ) 1)) ∧
    (∀ t : Fin 4 → ℝ, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      Matrix.det (fun j s : Fin 4 =>
        iteratedDerivWithin (s.val + 1) (φ j) (Set.Icc (0 : ℝ) 1) (t s)) ≠ 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, φ 0 t = t) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, φ 1 t = t ^ 2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin 2 (φ 2) (Set.Icc (0 : ℝ) 1) t| > c) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDerivWithin 3 (φ 2) (Set.Icc (0 : ℝ) 1) s *
          iteratedDerivWithin 4 (φ 3) (Set.Icc (0 : ℝ) 1) t -
        iteratedDerivWithin 3 (φ 3) (Set.Icc (0 : ℝ) 1) s *
          iteratedDerivWithin 4 (φ 2) (Set.Icc (0 : ℝ) 1) t| > c)

end Audit.A2675s4
