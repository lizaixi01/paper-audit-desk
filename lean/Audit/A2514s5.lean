import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2514s5

open Finset

noncomputable def cR (n k : ℕ) : ℝ := (Nat.choose n k : ℝ)

noncomputable def S1 (m : ℕ) : ℝ :=
  (∑ k ∈ range m, (-1 : ℝ) ^ k * cR (2 * m) k * ((m - k : ℕ) : ℝ) ^ (2 * m - 1))
    + 2 * ∑ k ∈ Icc 1 (m - 1), (-1 : ℝ) ^ k *
      ∑ l ∈ range (m - k), (-1 : ℝ) ^ l * cR (2 * m) l * ((m - k - l : ℕ) : ℝ) ^ (2 * m - 1)

noncomputable def S2 (m : ℕ) : ℝ :=
  ∑ l ∈ Icc 1 (2 * m), (-1 : ℝ) ^ l / 2 ^ l * (1 / (l : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) *
    cR (2 * m + 1) l *
    ∑ q ∈ range (l + 1), cR l q * (((2 * q : ℤ) - (l : ℤ)) : ℝ) ^ (2 * m)

noncomputable def geno (k : ℕ) : ℝ :=
  iteratedDeriv k (fun z : ℝ => 2 * z / (Real.exp z + 1)) 0

noncomputable def eulerP (k : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv k (fun z : ℝ => 2 * Real.exp (x * z) / (Real.exp z + 1)) 0

noncomputable def zetR (s : ℝ) : ℝ := (riemannZeta (s : ℂ)).re

noncomputable def Bc (m : ℕ) : ℝ := (2 ^ (2 * m) - 1) / (2 * m) * (bernoulli (2 * m) : ℝ)

noncomputable def Zc (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * ((2 * m).factorial : ℝ) * (2 ^ (2 * m) - 1) /
    ((2 * Real.pi) ^ (2 * m) * m) * zetR (2 * m)

noncomputable def Gc (m : ℕ) : ℝ := geno (2 * m) / m

def claim_1 : Prop :=
  ((∀ m : ℕ, 1 ≤ m →
      (bernoulli (2 * m) : ℝ) =
        (-1 : ℝ) ^ (m - 1) * m / (2 ^ (2 * m - 1) * (2 ^ (2 * m) - 1)) * S1 m
      ∧ (bernoulli (2 * m) : ℝ) =
        -m / (2 ^ (2 * m - 1) * (2 ^ (2 * m) - 1)) * S2 m)
  ∧ ∀ m : ℕ, 1 ≤ m →
      Bc (m + 1) = -∑ k ∈ Icc 1 m, cR (2 * m) (2 * k - 1) * Bc k * Bc (m - k + 1))
  ∧ ((∀ m : ℕ, 1 ≤ m →
      zetR (2 * m) =
        Real.pi ^ (2 * m) * m / (((2 * m).factorial : ℝ) * (2 ^ (2 * m) - 1)) * S1 m
      ∧ zetR (2 * m) =
        (-1 : ℝ) ^ m * Real.pi ^ (2 * m) * m /
          (((2 * m).factorial : ℝ) * (2 ^ (2 * m) - 1)) * S2 m)
  ∧ ∀ m : ℕ, 1 ≤ m →
      Zc (m + 1) = ∑ k ∈ Icc 1 m, cR (2 * m) (2 * k - 1) * Zc k * Zc (m - k + 1))
  ∧ ((∀ m : ℕ, 1 ≤ m →
      geno (2 * m) = (-1 : ℝ) ^ m * m / 2 ^ (2 * (m - 1)) * S1 m
      ∧ geno (2 * m) = 2 * m / 2 ^ (2 * m - 1) * S2 m)
  ∧ ∀ m : ℕ, 1 ≤ m →
      Gc (m + 1) = 1 / 4 * ∑ k ∈ Icc 1 m, cR (2 * m) (2 * k - 1) * Gc k * Gc (m - k + 1))
  ∧ ((∀ m : ℕ, 1 ≤ m →
      eulerP (2 * m - 1) 0 = (-1 : ℝ) ^ m / 2 ^ (2 * m - 1) * S1 m
      ∧ eulerP (2 * m - 1) 0 = 1 / 2 ^ (2 * m - 1) * S2 m)
  ∧ ∀ m : ℕ, 1 ≤ m →
      eulerP (2 * m + 1) 0 =
        1 / 2 * ∑ k ∈ Icc 1 m, cR (2 * m) (2 * k - 1) *
          eulerP (2 * k - 1) 0 * eulerP (2 * (m - k) + 1) 0)

end Audit.A2514s5
