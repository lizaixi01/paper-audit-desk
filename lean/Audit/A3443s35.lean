import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3443s35

noncomputable def WeightEnumerator (s : Multiset ℕ) : Polynomial ℕ :=
  (s.map fun w => Polynomial.X ^ w).sum

def claim_1 : Prop :=
  let q := 4
  let m := 6
  let N := q - 1
  let r := q ^ m
  let n := (r - 1) / N
  q = 4 ∧ m = 6 ∧ N = 3 ∧ r = 4096 ∧ n = 1365 ∧
    ∃ s : Multiset ℕ,
      s.card = r ∧
      s.count 0 = 1 ∧
      WeightEnumerator s =
        1 + 2730 * Polynomial.X ^ 1008 + 1365 * Polynomial.X ^ 1056

end Audit.A3443s35
