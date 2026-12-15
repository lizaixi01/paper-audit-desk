import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3473s12

def claim_1 : Prop :=
  let p : ℕ := 5
  let m : ℕ := 3
  let k : ℕ := 2
  let e := Nat.gcd m k
  let n := p^m - 1
  let dim := 2 * m
  let d := p^m - p^(m-1) - (p-1)/2 * p^((m+e-2)/2)
  let f1 := (p^(m-e) + p^((m-e)/2)) * (p^m - 1)
  let f2 := (p^m - 2*p^(m-e) + 1) * (p^m - 1)
  let f3 := (p^(m-e) - p^((m-e)/2)) * (p^m - 1)
  let W : Polynomial ℤ :=
    Polynomial.C (1 + (3720 : ℤ)^90) +
    Polynomial.C (9424 : ℤ) * Polynomial.X^100 +
    Polynomial.C (2480 : ℤ) * Polynomial.X^110
  n = 124 ∧ dim = 6 ∧ d = 90 ∧
  f1 = 3720 ∧ f2 = 9424 ∧ f3 = 2480 ∧
  (∀ i : ℕ, W.coeff i ≠ 0 → i ∈ ({0, 100, 110} : Finset ℕ)) ∧
  W.degree = 110

end Audit.A3473s12
