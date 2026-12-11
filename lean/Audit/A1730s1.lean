import Mathlib

set_option autoImplicit false

namespace Audit.A1730s1

def Ssum {K : Type} [Field K] : List ℕ → List K → ℕ → K
  | [], [], _ => 1
  | a :: as, x :: xs, n => ∑ i ∈ Finset.Icc 1 n, (x ^ i / (i : K) ^ a) * Ssum as xs i
  | _, _, _ => 0
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (a1 : ℕ) (ak : List ℕ) (b1 : ℕ) (bl : List ℕ)
    (x1 : K) (xk : List K) (y1 : K) (yk : List K) (n : ℕ),
    a1 ≠ 0 → (∀ a ∈ ak, a ≠ 0) → b1 ≠ 0 → (∀ b ∈ bl, b ≠ 0) →
    x1 ≠ 0 → (∀ x ∈ xk, x ≠ 0) → y1 ≠ 0 → (∀ y ∈ yk, y ≠ 0) →
    ak.length = xk.length → bl.length = yk.length → n ≠ 0 →
    Ssum (a1 :: ak) (x1 :: xk) n * Ssum (b1 :: bl) (y1 :: yk) n =
      (∑ i ∈ Finset.Icc 1 n, ((a1 : K) ^ i / (i : K) ^ a1) * Ssum ak xk i * Ssum (b1 :: bl) (y1 :: yk) i) +
      (∑ i ∈ Finset.Icc 1 n, ((b1 : K) ^ i / (i : K) ^ (Int.natAbs (b1 : ℤ))) * Ssum (a1 :: ak) (x1 :: xk) i * Ssum bl yk i) -
      (∑ i ∈ Finset.Icc 1 n, (((a1 : K) * (b1 : K)) ^ i / (i : K) ^ (a1 + b1)) * Ssum ak xk i * Ssum bl yk i)

end Audit.A1730s1
