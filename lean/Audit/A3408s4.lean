import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3408s4

noncomputable def paperDistanceSq (f : ℕ → ℂ) (X t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter Nat.Prime,
    (1 - (f p * star (Complex.exp (t * Complex.I * Complex.log (p : ℂ)))).re) / (p : ℝ)

noncomputable def paperM (f : ℕ → ℂ) (X : ℝ) : ℝ :=
  sInf (paperDistanceSq f X '' Set.Icc (-X) X)

def paperOneBounded (f : ℕ → ℂ) : Prop :=
  f 1 = 1 ∧ (∀ m n : ℕ, Nat.Coprime m n → f (m * n) = f m * f n) ∧
    ∀ n : ℕ, ‖f n‖ ≤ 1

noncomputable def claim_1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℕ → ℂ) (X h : ℝ),
      paperOneBounded f →
      X ≥ h → h ≥ 10 →
      (1 / X) * ∫ x in X..(2 * X),
        ‖(1 / h) * ∑ n ∈ (Finset.range (⌊x + h⌋₊ + 1)).filter
          (fun n : ℕ => x ≤ (n : ℝ)), f n‖ ^ 2 ≤
        C * (Real.exp (-paperM f X) * paperM f X +
          (Real.log (Real.log h)) ^ 2 / (Real.log h) ^ 2 +
          1 / (Real.log X) ^ (1 / 50 : ℝ))

end Audit.A3408s4
