import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3509s9

open Polynomial

def binaryPoint {K : Type} [Field K] {r : ℕ} (basis : Fin r → K) (i : ℕ) : K :=
  ∑ j : Fin r, ((i / 2 ^ j.val % 2 : ℕ) : K) * basis j

noncomputable def subspacePolynomial {K : Type} [Field K] (points : ℕ → K) (i : ℕ) : K[X] :=
  ∏ j ∈ Finset.range (2 ^ i), (X + C (points j))

noncomputable def branchPolynomial {K : Type} [Field K] (points data : ℕ → K) :
    ℕ → ℕ → ℕ → K[X]
  | 0, _, m => C (data m)
  | steps + 1, i, m =>
      let W := subspacePolynomial points i
      branchPolynomial points data steps (i + 1) m +
        C ((W.eval (points (2 ^ i)))⁻¹) * W *
          branchPolynomial points data steps (i + 1) (m + 2 ^ i)

-- Section II's binary point indexing and the printed degree bound after (11).
set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [Algebra (ZMod 2) K]
    (r : ℕ) (basis : Fin r → K), LinearIndependent (ZMod 2) basis →
    ∀ (j i : ℕ), j ≤ r → i ≤ j → ∀ (data : ℕ → K) (m : ℕ), m < 2 ^ i →
      (branchPolynomial (binaryPoint basis) data (j - i) i m).degree ≤
        ((2 ^ j / 2 ^ i - 1 : ℕ) : WithBot ℕ)

end Audit.A3509s9
