import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3348s20

open Finset
open scoped BigOperators

def zeroSumSubsets (F : Type) [Field F] [Fintype F] [DecidableEq F] (i : ℕ) : ℕ :=
  ((((Finset.univ : Finset F).erase 0).powersetCard i).filter
    (fun T => (∑ x ∈ T, x) = 0)).card

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (p : ℕ) (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p],
    let q := Fintype.card F
    ∀ k : ℕ, 0 < k → 2 * k ≤ q - 1 →
      ((q - 1).choose k : ℤ) - (q - 1).choose (k - 1) -
          ((q : ℤ) - 1) * (((q / p - 1).choose (k / p) : ℤ) -
            (q / p - 1).choose ((k - 1) / p)) ≤
        (q : ℤ) * ((zeroSumSubsets F k : ℤ) - zeroSumSubsets F (k - 1))

end Audit.A3348s20
