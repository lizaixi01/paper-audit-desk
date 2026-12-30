import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10246s38

noncomputable def lqclp_r {n : ℕ} (g b : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  dotProduct g (Matrix.mulVec H⁻¹ b)

def lqclp_Lambda_a (c r : ℝ) : Set ℝ :=
  {l : ℝ | l * c - r > 0 ∧ l ≥ 0}

def lqclp_Lambda_b (c r : ℝ) : Set ℝ :=
  {l : ℝ | l * c - r ≤ 0 ∧ l ≥ 0}

def claim_1 : Prop :=
  ∀ (n : ℕ) (g b : Fin n → ℝ) (c δ : ℝ),
    0 < δ →
    ∀ (H : Matrix (Fin n) (Fin n) ℝ),
    H.IsSymm →
    H.PosDef →
    (∃ x : Fin n → ℝ, dotProduct b x + c < 0 ∧ dotProduct x (Matrix.mulVec H x) < δ) →
    (c < 0 →
      lqclp_Lambda_a c (lqclp_r g b H) = Set.Ico (0 : ℝ) (lqclp_r g b H / c) ∧
      lqclp_Lambda_b c (lqclp_r g b H) = Set.Ici (lqclp_r g b H / c)) ∧
    (c > 0 →
      lqclp_Lambda_a c (lqclp_r g b H) = Set.Ici (lqclp_r g b H / c) ∧
      lqclp_Lambda_b c (lqclp_r g b H) = Set.Ico (0 : ℝ) (lqclp_r g b H / c))

end Audit.A10246s38
