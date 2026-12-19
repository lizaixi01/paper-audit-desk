import Mathlib
import Audit.A1764

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7687

open Audit.A1764

-- Factor out m by the falling-factorial recurrence.  We do not need
-- m to be nonzero or to avoid any of the roots of the polynomial.
theorem adjacent_binomial (m : ℚ) (n : ℕ) (hn : 1 ≤ n) :
    binomialValue (m + (n:ℚ) - 1) n =
    binomialValue (m + (n:ℚ) - 1) (n-1) * m / n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [binomialValue,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    ring_nf

theorem prove_claim_1 : Audit.A1764.claim_1 := by
  intro m d j hj hd
  have dj : j ≤ d := by omega
  have pos : (j:ℚ) ≠ 0 := by positivity
  have dn : ((d-j:ℕ):ℚ) ≠ 0 := by exact_mod_cast (show d-j ≠ 0 by omega)
  rw [pPolynomial,pPolynomial,Nat.sub_sub_self dj,
    adjacent_binomial m j hj, adjacent_binomial m (d-j) (by omega)]
  rw [show (d:ℚ)/j - 1 = ((d-j:ℕ):ℚ)/j by rw [Nat.cast_sub dj];field_simp]
  field_simp

end Sub.S7687
