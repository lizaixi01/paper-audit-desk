import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s65

def FinSupp (rho : ℕ → ℚ) : Prop := ∃ N, ∀ i, N ≤ i → rho i = 0

noncomputable def dmin (rho : ℕ → ℚ) : ℤ := by
  classical
  exact if h : ∃ i, rho i ≠ 0 then (Nat.find h : ℤ) else -1

noncomputable def dmax (rho : ℕ → ℚ) : ℤ := by
  classical
  exact if h : ∃ B, ∀ j, B < j → rho j = 0 then
    if h2 : ∃ i, rho i ≠ 0 then (Nat.findGreatest (fun i => rho i ≠ 0) (Nat.find h2) : ℤ) else -1
  else -1

noncomputable def nmin (rho : ℕ → ℚ) : ℕ := Int.toNat (dmin rho)

noncomputable def nmax (rho : ℕ → ℚ) : ℕ := Int.toNat (dmax rho)

def subE (rho : ℕ → ℚ) (a : ℚ) (i : ℕ) : ℕ → ℚ :=
  fun j => rho j - a * (if j = i then 1 else 0)

noncomputable def pK (a b : ℕ) (lam : ℝ) : ℝ :=
  (1 + lam) ^ (a : ℝ) + (1 + lam) ^ (b : ℝ) - 1

def claim_1 : Prop :=
  ∃ f : (ℕ → ℚ) → ℝ → ℝ,
    ∀ rho : ℕ → ℚ,
      (∀ i, 0 ≤ rho i) →
      FinSupp rho →
      ∀ lam : ℝ, 0 < lam →
        (dmin rho = -1 → f rho lam = (2 : ℝ) ^ ((rho 0 : ℚ) : ℝ)) ∧
        (dmin rho ≠ -1 ∧ (dmin rho : ℚ) * rho (nmin rho) ≤ (dmax rho : ℚ) * rho (nmax rho) →
          f rho lam =
            (pK (nmin rho) (nmax rho) lam) ^ ((((rho (nmin rho) : ℚ) / (dmax rho : ℚ)) : ℚ) : ℝ) *
              f (subE (subE rho (rho (nmin rho)) (nmin rho))
                  (((dmin rho : ℚ) / (dmax rho : ℚ)) * rho (nmin rho)) (nmax rho)) lam) ∧
        (dmin rho ≠ -1 ∧ (dmax rho : ℚ) * rho (nmax rho) ≤ (dmin rho : ℚ) * rho (nmin rho) →
          f rho lam =
            (pK (nmin rho) (nmax rho) lam) ^ ((((rho (nmax rho) : ℚ) / (dmin rho : ℚ)) : ℚ) : ℝ) *
              f (subE (subE rho (((dmax rho : ℚ) / (dmin rho : ℚ)) * rho (nmax rho)) (nmin rho))
                  (rho (nmax rho)) (nmax rho)) lam)

end Audit.A3789s65
