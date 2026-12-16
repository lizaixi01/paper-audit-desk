import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s30

noncomputable def paperCode (q r N : ℕ) : Set (Fin ((r - 1) / N) → ZMod q) :=
  Set.univ

noncomputable def paperWeightEnumerator : Polynomial ℤ :=
  Polynomial.C 1 +
    (6 : ℤ) • Polynomial.X ^ (961152677733830625644778 : ℕ) +
    (55 : ℤ) • Polynomial.X ^ (961152677735964537698190 : ℕ) +
    (55 : ℤ) • Polynomial.X ^ (961152677736445713944928 : ℕ) +
    (5 : ℤ) • Polynomial.X ^ (961152677738914357301436 : ℕ)

def claim_1 : Prop :=
  let q : ℕ := 3
  let m : ℕ := 55
  let r : ℕ := q ^ m
  let N : ℕ := 11 ^ 2
  (r - 1) / N = 1441729016604299000588186 ∧
    961152677733830625644778 ≤ (r - 1) / N ∧
    paperWeightEnumerator =
      Polynomial.C 1 +
        (6 : ℤ) • Polynomial.X ^ (961152677733830625644778 : ℕ) +
        (55 : ℤ) • Polynomial.X ^ (961152677735964537698190 : ℕ) +
        (55 : ℤ) • Polynomial.X ^ (961152677736445713944928 : ℕ) +
        (5 : ℤ) • Polynomial.X ^ (961152677738914357301436 : ℕ)

end Audit.A3443s30
