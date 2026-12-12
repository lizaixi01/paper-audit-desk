import Mathlib

set_option autoImplicit false

namespace Audit.A2514s5

def genocchiNumber (n : ℕ) : ℚ :=
  2 * (1 - (2 : ℚ) ^ n) * bernoulli n
def eulerAtZero (n : ℕ) : ℚ :=
  genocchiNumber (n + 1) / ((n : ℚ) + 1)
def scriptBernoulli (m : ℕ) : ℚ :=
  ((2 : ℚ) ^ (2 * m) - 1) / (2 * (m : ℚ)) * bernoulli (2 * m)
noncomputable def scriptZeta (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * (Nat.factorial (2 * m) : ℂ) * ((2 : ℂ) ^ (2 * m) - 1) / ((2 * (Real.pi : ℂ)) ^ (2 * m) * (m : ℂ)) * riemannZeta (2 * (m : ℂ))
def scriptGenocchi (m : ℕ) : ℚ :=
  genocchiNumber (2 * m) / (m : ℚ)
def firstSum (m : ℕ) : ℚ :=
  (∑ k ∈ Finset.Icc 0 (m - 1), (-1 : ℚ) ^ k * (Nat.choose (2 * m) k : ℚ) * ((m : ℚ) - (k : ℚ)) ^ (2 * m - 1)) + 2 * (∑ k ∈ Finset.Icc 1 (m - 1), (-1 : ℚ) ^ k * (∑ j ∈ Finset.Icc 0 (m - k - 1), (-1 : ℚ) ^ j * (Nat.choose (2 * m) j : ℚ) * ((m : ℚ) - (k : ℚ) - (j : ℚ)) ^ (2 * m - 1)))
def secondSum (m : ℕ) : ℚ :=
  ∑ l ∈ Finset.Icc 1 (2 * m), (-1 : ℚ) ^ l * (1 / ((2 : ℚ) ^ l)) * (1 / (l : ℚ) - 1 / ((m : ℚ) + 1)) * (Nat.choose (2 * m + 1) l : ℚ) * (∑ q ∈ Finset.Icc 0 l, (Nat.choose l q : ℚ) * (2 * (q : ℚ) - (l : ℚ)) ^ (2 * m))
def claim_1 : Prop :=
  ∀ m : ℕ, 0 < m →
    bernoulli (2 * m) = (-1 : ℚ) ^ (m - 1) * (m : ℚ) / ((2 : ℚ) ^ (2 * m - 1) * ((2 : ℚ) ^ (2 * m) - 1)) * firstSum m ∧
    bernoulli (2 * m) = -((m : ℚ) / ((2 : ℚ) ^ (2 * m - 1) * ((2 : ℚ) ^ (2 * m) - 1)) * secondSum m) ∧
    scriptBernoulli m = ((2 : ℚ) ^ (2 * m) - 1) / (2 * (m : ℚ)) * bernoulli (2 * m) ∧
    scriptBernoulli (m + 1) = -((∑ k ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * k - 1) : ℚ) * scriptBernoulli k * scriptBernoulli (m - k + 1))) ∧
    riemannZeta (2 * (m : ℂ)) = (Real.pi : ℂ) ^ (2 * m) * (m : ℂ) / ((Nat.factorial (2 * m) : ℂ) * ((2 : ℂ) ^ (2 * m) - 1)) * (firstSum m : ℂ) ∧
    riemannZeta (2 * (m : ℂ)) = (-1 : ℂ) ^ m * (Real.pi : ℂ) ^ (2 * m) * (m : ℂ) / ((Nat.factorial (2 * m) : ℂ) * ((2 : ℂ) ^ (2 * m) - 1)) * (secondSum m : ℂ) ∧
    scriptZeta m = (-1 : ℂ) ^ m * (Nat.factorial (2 * m) : ℂ) * ((2 : ℂ) ^ (2 * m) - 1) / ((2 * (Real.pi : ℂ)) ^ (2 * m) * (m : ℂ)) * riemannZeta (2 * (m : ℂ)) ∧
    scriptZeta (m + 1) = (∑ k ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * k - 1) : ℂ) * scriptZeta k * scriptZeta (m - k + 1)) ∧
    genocchiNumber (2 * m) = (-1 : ℚ) ^ m * (m : ℚ) / ((2 : ℚ) ^ (2 * (m - 1))) * firstSum m ∧
    genocchiNumber (2 * m) = 2 * (m : ℚ) / ((2 : ℚ) ^ (2 * m - 1)) * secondSum m ∧
    scriptGenocchi m = genocchiNumber (2 * m) / (m : ℚ) ∧
    scriptGenocchi (m + 1) = (1 / 4 : ℚ) * (∑ k ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * k - 1) : ℚ) * scriptGenocchi k * scriptGenocchi (m - k + 1)) ∧
    eulerAtZero (2 * m - 1) = (-1 : ℚ) ^ m / ((2 : ℚ) ^ (2 * m - 1)) * firstSum m ∧
    eulerAtZero (2 * m - 1) = (1 / ((2 : ℚ) ^ (2 * m - 1))) * secondSum m ∧
    eulerAtZero (2 * m + 1) = (1 / 2 : ℚ) * (∑ k ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * k - 1) : ℚ) * eulerAtZero (2 * k - 1) * eulerAtZero (2 * (m - k) + 1))

end Audit.A2514s5
