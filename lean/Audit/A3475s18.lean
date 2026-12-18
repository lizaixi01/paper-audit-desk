import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3475s18

open scoped BigOperators

def maxSolutions {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (P : K → K) (c : K) : ℕ :=
  (Finset.univ : Finset (K × K)).sup fun ab =>
    (Finset.univ.filter (fun x => P (x + ab.1) - c * P x = ab.2)).card

def subgroupZero {K : Type} [Field K] (w : K) : Set K := {x | ∃ j : ℕ, x = w ^ (3 * j)}

def examplePolynomial {K : Type} [Field K] (w x : K) : K :=
  x * ((∑ i ∈ Finset.Icc 1 2, x ^ (85 * i)) + w)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K = 2 ^ 8 →
    ∀ w : K, (∀ x : K, x ≠ 0 → ∃ j : ℕ, x = w ^ j) →
      ∀ c : K, c ≠ 1 →
        let s := subgroupZero w
        let a := (1-c)*(w+3-1)
        let b := (1-c)*(w-1)
        ((1-3/a ∈ s ∧ 1+3/b ∈ s) ∨ (1+c*3/a ∈ s ∧ 1-c*3/b ∈ s)) →
          (c = 0 → maxSolutions (examplePolynomial w) c = 1) ∧
          (c ≠ 0 → maxSolutions (examplePolynomial w) c = 2)

end Audit.A3475s18
