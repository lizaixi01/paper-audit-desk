import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s75

def BigOAtTop (f g : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |f n| ≤ c * |g n|

def TendsToInfinity (f : ℕ → ℝ) : Prop :=
  ∀ M : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M ≤ f n

noncomputable def IntPart (x : ℝ) : ℤ := Int.floor x

def IsFirstInteger (δ : ℕ → ℝ) (p : ℕ → ℕ) (n : ℕ) (k : ℕ) : Prop :=
  1 ≤ k ∧
    IntPart ((δ n) ^ k * (p n : ℝ)) < (n : ℤ) ∧
    ∀ j : ℕ, 1 ≤ j → j < k →
      (n : ℤ) ≤ IntPart ((δ n) ^ j * (p n : ℝ))

def Condition1 (p : ℕ → ℕ) (κ ξ : ℝ) : Prop :=
  0 < ξ ∧ ξ < 1 - 2 * κ ∧
    BigOAtTop (fun n : ℕ => Real.log (p n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ξ) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → n < p n

def claim_1 : Prop :=
  ∀ (p : ℕ → ℕ)
    (δ lam stepError accumulatedError : ℕ → ℝ)
    (k : ℕ → ℕ)
    (κ τ ξ θ C0 : ℝ),
    0 ≤ κ →
    0 ≤ τ →
    Condition1 p κ ξ →
    2 * κ + τ < 1 →
    0 < θ ∧ θ < 1 - 2 * κ - τ →
    0 < C0 →
    (∀ n : ℕ, 0 < δ n ∧ δ n < 1) →
    (∀ n : ℕ, 0 < lam n) →
    TendsToInfinity (fun n : ℕ =>
      δ n * (n : ℝ) ^ (1 - 2 * κ - τ)) →
    TendsToInfinity (fun n : ℕ =>
      δ n * (n : ℝ) ^ θ) →
    TendsToInfinity (fun n : ℕ =>
      lam n / ((p n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ))) →
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsFirstInteger δ p n (k n)) →
    (∀ n : ℕ, 0 ≤ stepError n ∧ 0 ≤ accumulatedError n) →
    (∀ n : ℕ,
      accumulatedError n ≤ (k n : ℝ) * stepError n) →
    BigOAtTop stepError
      (fun n : ℕ =>
        Real.exp (-C0 * (n : ℝ) ^ (1 - 2 * κ) /
          Real.log (n : ℝ))) →
    BigOAtTop (fun n : ℕ => (k n : ℝ))
      (fun n : ℕ => Real.log (p n : ℝ) / Real.log (n : ℝ)) ∧
    BigOAtTop (fun n : ℕ => (k n : ℝ))
      (fun n : ℕ => (n : ℝ) ^ ξ) ∧
    ∃ C : ℝ, 0 < C ∧
      BigOAtTop accumulatedError
        (fun n : ℕ =>
          Real.exp (-C * (n : ℝ) ^ (1 - 2 * κ) /
            Real.log (n : ℝ)))

end Audit.A10236s75
