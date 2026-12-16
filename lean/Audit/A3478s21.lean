import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s21

noncomputable def paper_e (α : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (α : ℂ))

noncomputable def paper_prime_set (ε : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.range (⌈ε ^ 2 * (H : ℝ)⌉₊ + 1)).filter fun p =>
    p.Prime ∧ ε ^ 2 / 2 * (H : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ ε ^ 2 * (H : ℝ)

noncomputable def paper_S_H (ε : ℝ) (H : ℕ) (c : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ paper_prime_set ε H, c p / (p : ℂ) * paper_e (α * (p : ℝ))

def claim_1 : Prop :=
  ∀ (a : ℕ) (ε : ℝ),
    0 < a → 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : ℕ) (c : ℕ → ℂ),
        1 < H → a ∣ H →
        (∀ p : ℕ, p.Prime → ‖c p‖ = 1) →
        (∑ k ∈ Finset.range (a * H),
          ‖paper_S_H ε H c ((k : ℝ) / ((a * H : ℕ) : ℝ))‖ ^ 4) ≤
          C * (1 / (Real.log (H : ℝ)) ^ 4)

end Audit.A3478s21
