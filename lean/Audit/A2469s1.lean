import Mathlib

set_option autoImplicit false

namespace Audit.A2469s1

def oddPrimeDivisors (q : ℕ) : Finset ℕ :=
  (q ^ 2 - 1).primeFactors.filter (fun p => Nat.Prime p ∧ p % 2 = 1)

def IsThreeSparse (K : Type) [Field K] [DecidableEq K] (n : ℕ) : Prop :=
  ∀ f : Polynomial K, Irreducible f → f ∣ (Polynomial.X ^ n - 1) →
    f.support.card = 2 ∨ f.support.card = 3

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (r n : ℕ),
    Nat.Prime r → Odd r →
    (∃ k : ℕ, 0 < k ∧ Fintype.card K = r ^ k) →
    0 < n → ¬ r ∣ n →
    (IsThreeSparse K n ↔
      ∃ e : ℕ → ℕ, n = ∏ p ∈ oddPrimeDivisors (Fintype.card K), p ^ e p)

end Audit.A2469s1
