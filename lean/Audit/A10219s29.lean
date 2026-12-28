import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10219s29

open scoped Classical

noncomputable def bitsum (n : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if x i = true then (1 : ℝ) else (0 : ℝ)

noncomputable def mass (n : ℕ) (p : ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if x i = true then p else (1 - p)

noncomputable def expectation (n : ℕ) (p : ℝ) : ℝ :=
  ∑ x : Fin n → Bool, bitsum n x * mass n p x

noncomputable def probGreater (n : ℕ) (p : ℝ) (t : ℝ) : ℝ :=
  ∑ x : Fin n → Bool,
    if t * expectation n p < bitsum n x then mass n p x else (0 : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
    ∀ (t : ℝ), 0 < t →
      probGreater n p t ≤
        Real.exp (-(t ^ 2 / (2 + 2 * t / 3) * expectation n p))

end Audit.A10219s29
