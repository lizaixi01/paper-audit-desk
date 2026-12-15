import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s5

noncomputable def circle_e (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * t)

noncomputable def prime_coefficients (H : ℕ) (ε : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor (ε ^ 2 * H) + 1)).filter
    (fun p => p.Prime ∧ ε ^ 2 * H / 2 < (p : ℝ) ∧ (p : ℝ) ≤ ε ^ 2 * H)

noncomputable def circle_S (H : ℕ) (ε : ℝ) (c : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ p ∈ prime_coefficients H ε, c p / (p : ℂ) * circle_e (α * p)

noncomputable def circle_Xi (a H : ℕ) (b h : ℤ) (ε : ℝ) (c : ℕ → ℂ) : Finset ℕ :=
  (Finset.range H).filter fun ξ =>
    ∃ η ∈ Finset.range a,
      ε ^ 2 / Real.log H ≤
        ‖circle_S H ε c
          (-((b + h : ℤ) : ℝ) * (η : ℝ) / (a : ℝ)
            - (h : ℝ) * (ξ : ℝ) / (H : ℝ))‖

noncomputable def claim_1 : Prop :=
  ∀ a : ℕ, ∀ b h : ℤ, h ≠ 0 →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (H : ℕ) (ε : ℝ) (c : ℕ → ℂ) (x₁ : ℕ → ℂ) (x₂ : ℤ → ℂ),
        0 < a → 0 < H → a ∣ H → 0 < ε →
        (∀ p, p.Prime → ‖c p‖ = 1) →
        (∀ j, 1 ≤ j → j ≤ H → ‖x₁ j‖ ≤ 1) →
        (∀ j : ℤ, 1 ≤ j → j ≤ (H : ℤ) → ‖x₂ j‖ ≤ 1) →
        ‖∑ p ∈ prime_coefficients H ε,
            c p / (p : ℂ) *
              ∑ j ∈ Finset.Icc 1 H,
                (if 1 ≤ (j : ℤ) + (p : ℤ) * h ∧
                    (j : ℤ) + (p : ℤ) * h ≤ (H : ℤ) ∧
                    (j : ℤ) % (a : ℤ) = ((p : ℤ) * b) % (a : ℤ)
                  then x₁ j * x₂ ((j : ℤ) + (p : ℤ) * h) else 0)‖ ≤
          C * ((H : ℝ) / Real.log H) *
            (ε ^ 2 +
              ∑ ξ ∈ circle_Xi a H b h ε c,
                (1 / (H : ℝ)) *
                  ‖∑ j ∈ Finset.Icc 1 H,
                      x₁ j * circle_e (-(j : ℝ) * (ξ : ℝ) / (H : ℝ))‖)

end Audit.A3478s5
