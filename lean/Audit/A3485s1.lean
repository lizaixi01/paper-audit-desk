import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3485s1

def claim_1 : Prop :=
  ∀ (n d e : ℕ), 0 < n → 0 < d → 0 < e → d ∣ n → e ∣ n → ∀ (r s : ℤ),
    let S : ℤ :=
      Finset.sum
        (Finset.filter
          (fun (a : ℕ) =>
            Nat.Coprime a n ∧ (a : ℤ) % (d : ℤ) = r % (d : ℤ) ∧ (a : ℤ) % (e : ℤ) = s % (e : ℤ))
          (Finset.Icc (1 : ℕ) n))
        (fun (_ : ℕ) => (1 : ℤ))
    let M1 : ℤ :=
      Finset.sum
        (Finset.filter
          (fun (a : ℕ) =>
            (a : ℤ) % (d : ℤ) = r % (d : ℤ) ∧ (a : ℤ) % (e : ℤ) = s % (e : ℤ))
          (Finset.Icc (1 : ℕ) n))
        (fun (a : ℕ) =>
          Finset.sum (Nat.divisors (Nat.gcd a n)) (fun (δ : ℕ) => ArithmeticFunction.moebius δ))
    let M2 : ℤ :=
      Finset.sum (Nat.divisors n) (fun (δ : ℕ) =>
        ArithmeticFunction.moebius δ *
          Finset.sum
            (Finset.filter
              (fun (j : ℕ) =>
                ((δ : ℤ) * (j : ℤ)) % (d : ℤ) = r % (d : ℤ) ∧
                ((δ : ℤ) * (j : ℤ)) % (e : ℤ) = s % (e : ℤ))
              (Finset.Icc (1 : ℕ) (n / δ)))
            (fun (_ : ℕ) => (1 : ℤ)))
    S = M1 ∧ M1 = M2

end Audit.A3485s1
