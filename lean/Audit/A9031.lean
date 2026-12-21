import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9031

def repCount : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | a :: as, n =>
      if a = 0 then 0
      else ∑ k ∈ Finset.range (n / a + 1), repCount as (n - a * k)

def repCountZ (A : List ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then repCount A n.toNat else 0

noncomputable def pFrob (A : List ℕ) (p : ℕ) : ℤ :=
  sSup {n : ℤ | repCountZ A n ≤ p}

def claim_1 : Prop :=
  ∀ p h : ℕ,
    (p, h) ∈ [(3, 4), (4, 4), (5, 5), (6, 5), (7, 5), (8, 5), (9, 6), (10, 6), (11, 6),
      (12, 6), (13, 6), (14, 6), (15, 7), (16, 7), (17, 7), (18, 7), (19, 7), (20, 7),
      (21, 7), (22, 7), (23, 7), (24, 8)] →
    ∀ i k : ℕ, 3 ≤ i → 3 ≤ k → i + h ≤ k →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] p =
        pFrob [Nat.fib i, Nat.fib (i + 2)] p

end Audit.A9031
