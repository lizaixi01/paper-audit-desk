import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s60

def σ₁ (n : ℕ) : ℕ := (Nat.divisors n).sum (fun d => d)

def e2three_coeff (n : ℕ) : ℚ :=
  if n = 0 then
    1
  else
    12 * ((σ₁ n : ℚ) - if n % 3 = 0 then σ₁ (n / 3) else 0)

def etaQuotientCoeff (n : ℕ) : ℤ :=
  ∑ a : Fin (n + 1) → Fin 7,
    ∑ b : Fin (n + 1) → Fin 3,
      (∏ i : Fin (n + 1),
        (if a i % 2 = 0 then
          (Nat.choose 6 (a i).val : ℤ)
        else
          -(Nat.choose 6 (a i).val : ℤ))) *
      (∏ i : Fin (n + 1),
        (if b i % 2 = 0 then
          ((b i).val + 1 : ℤ)
        else
          -((b i).val + 1 : ℤ))) *
      (if (∑ i : Fin (n + 1), (a i).val * (i.val + 1)) +
          3 * ∑ i : Fin (n + 1), (b i).val * (i.val + 1) = n then 1 else 0)

def f3A_coeff (n : ℕ) : ℚ :=
  (3 / 2 : ℚ) * e2three_coeff n

def f3B_coeff (n : ℕ) : ℚ :=
  2 * (etaQuotientCoeff n : ℚ)

def Congruent (m : ℤ) (F G : ℕ → ℚ) : Prop :=
  ∀ n, ∃ z : ℤ, F n - G n = (m : ℚ) * (z : ℚ)

def claim_1 : Prop :=
  Congruent 3 f3B_coeff (fun n => 2 * e2three_coeff n) ∧
  Congruent 27
    (fun n => 4 * f3A_coeff n - 12 * f3B_coeff n)
    (fun n => 9 * e2three_coeff n)

end Audit.A2892s60
