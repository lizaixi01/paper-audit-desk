import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2514s5

noncomputable def bernVal (n : ℕ) : ℝ := (bernoulli n : ℝ)

noncomputable def genVal (n : ℕ) : ℝ :=
  ((deriv^[n]) (fun z : ℝ => 2 * z / (Real.exp z + 1))) 0

noncomputable def eulerVal (n : ℕ) (x : ℝ) : ℝ :=
  ((deriv^[n]) (fun z : ℝ => 2 * Real.exp (x * z) / (Real.exp z + 1))) 0

noncomputable def zetaVal (m : ℕ) : ℝ := (riemannZeta (2 * (m : ℂ))).re

noncomputable def sumA (m : ℕ) : ℝ :=
  (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * (Nat.choose (2 * m) k : ℝ) * ((m : ℝ) - k) ^ (2 * m - 1))
  + 2 * (∑ k ∈ Finset.Icc 1 (m - 1), (-1 : ℝ) ^ k *
      (∑ ell ∈ Finset.range (m - k), (-1 : ℝ) ^ ell * (Nat.choose (2 * m) ell : ℝ) *
        (((m : ℝ) - k - ell) ^ (2 * m - 1))))

noncomputable def sumB (m : ℕ) : ℝ :=
  ∑ ell ∈ Finset.Icc 1 (2 * m), (-1 : ℝ) ^ ell / (2 : ℝ) ^ ell *
    (1 / (ell : ℝ) - 1 / ((m : ℝ) + 1)) * (Nat.choose (2 * m + 1) ell : ℝ) *
    (∑ q ∈ Finset.range (ell + 1), (Nat.choose ell q : ℝ) * (2 * (q : ℝ) - (ell : ℝ)) ^ (2 * m))

noncomputable def bernCal (m : ℕ) : ℝ :=
  ((2 : ℝ) ^ (2 * m) - 1) / (2 * (m : ℝ)) * bernVal (2 * m)

noncomputable def zetaCal (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * ((Nat.factorial (2 * m) : ℝ) * ((2 : ℝ) ^ (2 * m) - 1) /
    (((2 * Real.pi) ^ (2 * m)) * (m : ℝ))) * zetaVal m

noncomputable def genCal (m : ℕ) : ℝ := genVal (2 * m) / (m : ℝ)

noncomputable def claim_1 : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    bernVal (2 * m) =
        (-1 : ℝ) ^ (m - 1) * ((m : ℝ) / ((2 : ℝ) ^ (2 * m - 1) * ((2 : ℝ) ^ (2 * m) - 1))) * sumA m ∧
    bernVal (2 * m) =
        -((m : ℝ) / ((2 : ℝ) ^ (2 * m - 1) * ((2 : ℝ) ^ (2 * m) - 1))) * sumB m ∧
    bernCal (m + 1) =
        -∑ k ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * k - 1) : ℝ) * bernCal k * bernCal (m - k + 1) ∧
    zetaVal m =
        (Real.pi ^ (2 * m) * (m : ℝ)) /
          ((Nat.factorial (2 * m) : ℝ) * ((2 : ℝ) ^ (2 * m) - 1)) * sumA m ∧
    zetaVal m =
        (-1 : ℝ) ^ m * (Real.pi ^ (2 * m) * (m : ℝ)) /
          ((Nat.factorial (2 * m) : ℝ) * ((2 : ℝ) ^ (2 * m) - 1)) * sumB m ∧
    zetaCal (m + 1) =
        ∑ k ∈ Finset.Icc 1 m, (Nat.choose (2 * m) (2 * k - 1) : ℝ) * zetaCal k * zetaCal (m - k + 1) ∧
    genVal (2 * m) =
        (-1 : ℝ) ^ m * ((m : ℝ) / (2 : ℝ) ^ (2 * (m - 1))) * sumA m ∧
    genVal (2 * m) =
        ((2 * (m : ℝ)) / (2 : ℝ) ^ (2 * m - 1)) * sumB m ∧
    genCal (m + 1) =
        (1 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 m,
          (Nat.choose (2 * m) (2 * k - 1) : ℝ) * genCal k * genCal (m - k + 1) ∧
    eulerVal (2 * m - 1) 0 =
        ((-1 : ℝ) ^ m / (2 : ℝ) ^ (2 * m - 1)) * sumA m ∧
    eulerVal (2 * m - 1) 0 =
        (1 / (2 : ℝ) ^ (2 * m - 1)) * sumB m ∧
    eulerVal (2 * m + 1) 0 =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 m,
          (Nat.choose (2 * m) (2 * k - 1) : ℝ) * eulerVal (2 * k - 1) 0 *
            eulerVal (2 * (m - k) + 1) 0

end Audit.A2514s5
