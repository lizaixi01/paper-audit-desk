import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A1633s7

def quadChar {K : Type*} [Field K] [Fintype K] [DecidableEq K] (x : K) : ℤ :=
  let q := Fintype.card K
  if x = 0 then 0
  else if x ^ ((q - 1) / 2) = (1 : K) then 1
  else -1

def U1set {K : Type*} [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun u => quadChar (u + 1) = quadChar (u - 1))

def U10set {K : Type*} [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun u =>
    quadChar (u + 1) = quadChar (u - 1) ∧ quadChar (u - 1) = -(quadChar (5 * u + 3)))

def U11set {K : Type*} [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun u =>
    quadChar (u + 1) = quadChar (u - 1) ∧ quadChar (u - 1) = -(quadChar (5 * u - 3)))

def U12set {K : Type*} [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun u =>
    quadChar (u + 1) = quadChar (u - 1) ∧ quadChar (u + 1) = quadChar (5 * u + 3) ∧
      quadChar (5 * u + 3) = quadChar (5 * u - 3))

def claim_1 : Prop :=
  ∀ (p n : ℕ) (K : Type*) [Field K] [Fintype K] [DecidableEq K],
    Nat.Prime p → p % 4 = 3 → Odd n → p ^ n ≥ 7 →
    Fintype.card K = p ^ n →
    (2 : ℤ) * ↑(U1set (K := K)).card = (p : ℤ) ^ n - 3 ∧
    (4 : ℤ) * ↑(U10set (K := K) ∪ U11set (K := K)).card =
      (p : ℤ) ^ n - 1 + 2 * quadChar (5 : K) ∧
    (p ^ n > 19 → (U12set (K := K)).card > 0)

end Audit.A1633s7
