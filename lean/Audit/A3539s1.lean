import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3539s1

open Polynomial

def termsCard {F : Type*} [CommRing F] (f : F[X]) : ℕ := f.support.card

def is3Sparse {F : Type*} [Field F] [DecidableEq F] (n : ℕ) : Prop :=
  ∀ f : F[X], Irreducible f → f ∣ X ^ n - C (1:F) →
    termsCard f = 2 ∨ termsCard f = 3

def oddPrimeDivSet (q : ℕ) : Finset ℕ :=
  Finset.filter (fun p => Nat.Prime p ∧ p % 2 = 1 ∧ p ∣ q ^ 2 - 1) (Finset.range (q * q))

def claim_1 : Prop :=
  ∀ (r k : ℕ), Nat.Prime r → r % 2 = 1 → 0 < k →
    ∀ (F : Type) [Field F] [DecidableEq F] [Fintype F], Nat.card F = r ^ k →
      ∀ n : ℕ, 0 < n → ¬ r ∣ n →
        is3Sparse (F := F) n ↔
          ∃ e : ℕ → ℕ, n = ∏ p ∈ oddPrimeDivSet (r ^ k), p ^ e p

end Audit.A3539s1
