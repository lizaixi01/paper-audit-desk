import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s15

def claim_1 : Prop :=
  ∀ (n d e : ℕ) (r s : ℤ),
    0 < n → 0 < d → 0 < e →
    d ∣ n → e ∣ n →
    Int.gcd r (d : ℤ) = 1 →
    Int.gcd s (e : ℤ) = 1 →
    (Nat.gcd d e : ℤ) ∣ r - s →
    let S : ℚ :=
      (((Finset.Icc 1 n).filter (fun a : ℕ =>
        Nat.Coprime a n ∧ (d : ℤ) ∣ ((a : ℤ) - r) ∧ (e : ℤ) ∣ ((a : ℤ) - s))).card : ℚ)
    let t1 : ℚ :=
      ((n : ℚ) / (Nat.lcm d e : ℚ)) *
        (∑ δ ∈ n.divisors.filter (fun δ : ℕ => Nat.Coprime δ (d * e)),
          ((ArithmeticFunction.moebius δ : ℤ) : ℚ) / (δ : ℚ))
    let t2 : ℚ :=
      ((n : ℚ) / (Nat.lcm d e : ℚ)) *
        (((Nat.totient n : ℚ) / (n : ℚ)) /
          ((Nat.totient (d * e) : ℚ) / ((d * e : ℕ) : ℚ)))
    let t3 : ℚ :=
      ((Nat.totient n : ℚ) / (Nat.totient (d * e) : ℚ)) * (Nat.gcd d e : ℚ)
    S = t1 ∧ t1 = t2 ∧ t2 = t3

end Audit.A3485s15
