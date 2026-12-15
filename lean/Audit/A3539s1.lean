import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s1

universe u

def oddPrimeDivisors (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun p => p % 2 = 1)

def is3Sparse (F : Type u) [Field F] (n : ℕ) : Prop :=
  ∀ f : Polynomial F, Irreducible f → f ∣ (Polynomial.X ^ n - 1) →
    f.support.card = 2 ∨ f.support.card = 3

def claim_1 : Prop :=
  ∀ (q r k : ℕ), r.Prime → Odd r → 0 < k → q = r ^ k →
    ∀ (F : Type u) [Field F] [Fintype F], Fintype.card F = q →
      ∀ n : ℕ, 0 < n → ¬ r ∣ n →
        (is3Sparse F n ↔
          ∃ e : ℕ → ℕ, n = ∏ p ∈ oddPrimeDivisors (q ^ 2 - 1), p ^ e p)

end Audit.A3539s1
