import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A1755

open scoped BigOperators

noncomputable def signedStirling (n k : Nat) : ℚ :=
  (∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (j : ℚ))).coeff k

def reciprocalChains : Nat → Nat → ℚ
  | _, 0 => 1
  | 0, _+1 => 0
  | upper+1, k+1 =>
      reciprocalChains upper (k+1) + (1 / (upper+1 : Nat) : ℚ)*reciprocalChains upper k

def claim_1 : Prop :=
  ∀ n i : Nat, 1 ≤ i → i ≤ n →
    signedStirling n i = (-1 : ℚ)^(n+i) * ((n-1).factorial : ℚ) * reciprocalChains (n-1) (i-1)

end Audit.A1755
