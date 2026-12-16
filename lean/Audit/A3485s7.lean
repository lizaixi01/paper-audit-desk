import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s7

open scoped BigOperators

noncomputable def arithmeticGcd (xs : List ℕ) : ℕ := xs.foldl Nat.gcd 0

noncomputable def menonLHS
    (n : ℕ) (F : ℕ → ℂ) (m k : ℕ)
    (s : Fin m → ℤ) (χ : Fin m → ℕ → ℂ)
    (w : Fin k → ℤ) : ℂ :=
  ∑ a : Fin m → Fin n, ∑ b : Fin k → Fin n,
    F (arithmeticGcd
      ((List.ofFn fun j : Fin m => (a j).val + 1 - (s j).natAbs) ++
       (List.ofFn fun l : Fin k => (b l).val + 1) ++ [n])) *
    (∏ j : Fin m, χ j ((a j).val + 1)) *
    (∏ l : Fin k,
      Complex.exp (2 * Real.pi * Complex.I * (w l : ℂ) *
        ((b l).val + 1 : ℂ) / (n : ℂ)))

def claim_1 : Prop :=
  ∀ (n : ℕ) (F : ℕ → ℂ) (m k : ℕ)
    (s : Fin m → ℤ) (d : Fin m → ℕ)
    (χ : Fin m → ℕ → ℂ) (w : Fin k → ℤ),
    0 < n →
    (∀ j : Fin m, d j ∣ n ∧ 0 < d j) →
    (∀ (j : Fin m) (a : ℕ), ¬ Nat.Coprime a n → χ j a = 0) →
    (∃ j : Fin m, 1 < Nat.gcd (s j).natAbs (d j)) →
    menonLHS n F m k s χ w = 0

end Audit.A3485s7
