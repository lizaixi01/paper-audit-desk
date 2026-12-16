import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3478s8

noncomputable def primeSetH (eps : ℝ) (H : ℕ) : Finset ℕ :=
  (Finset.range (Nat.floor (eps ^ 2 * (H : ℝ)) + 1)).filter fun p =>
    Nat.Prime p ∧ eps ^ 2 / 2 * (H : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ eps ^ 2 * (H : ℝ)

def completelyMultiplicativeUnitCircle (g : ℕ → ℂ) : Prop :=
  (∀ m n : ℕ, m ≠ 0 → n ≠ 0 → g (m * n) = g m * g n) ∧
    (∀ n : ℕ, n ≠ 0 → ‖g n‖ = 1)

noncomputable def phaseSum (eps : ℝ) (H : ℕ) (g1 g2 : ℕ → ℂ) (alpha : ℝ) : ℂ :=
  Finset.sum (primeSetH eps H) fun p =>
    (star (g1 p) * star (g2 p) / (p : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (alpha : ℂ) * (p : ℂ))

noncomputable def exceptionalFrequencies
    (a : ℕ) (b h : ℤ) (eps : ℝ) (H : ℕ)
    (g1 g2 : ℕ → ℂ) : Finset (Fin H) :=
  Finset.univ.filter fun xi =>
    ∃ eta : Fin a,
      eps ^ 2 / Real.log (H : ℝ) ≤
        ‖phaseSum eps H g1 g2
          (-((b + h : ℤ) : ℝ) * (eta.val : ℝ) / (a : ℝ) -
            (h : ℝ) * (xi.val : ℝ) / (H : ℝ))‖

def claim_1 : Prop :=
  ∀ (a : ℕ) (h : ℤ),
    0 < a →
    h ≠ 0 →
    ∃ Cfun : ℝ → ℝ,
      (∀ eps : ℝ, 0 ≤ Cfun eps) ∧
      ∀ (b : ℤ),
        ∃ delta : ℝ,
          0 < delta ∧
          ∀ (eps : ℝ),
            0 < eps →
            eps ≤ delta →
            ∃ H0 : ℕ,
              3 ≤ H0 ∧
              ∀ (Hminus Hplus H : ℕ) (g1 g2 : ℕ → ℂ),
                H0 ≤ Hminus →
                Hminus ≤ H →
                H ≤ Hplus →
                a ∣ H →
                completelyMultiplicativeUnitCircle g1 →
                completelyMultiplicativeUnitCircle g2 →
                (exceptionalFrequencies a b h eps H g1 g2).card ≤ Cfun eps

end Audit.A3478s8
