import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2892s57

inductive MathieuClass
  | A1 | A2 | B2 | A3 | B3 | A4 | B4 | C4 | A5 | A6 | B6
  | A7 | B7 | A8 | A10 | A11 | A12 | B12 | A14 | B14
  | A15 | B15 | A21 | B21 | A23 | B23

def claim_1 : Prop :=
  ∀ n : ℕ,
    (5 : ℤ) ∣
      ((0 : ℤ) + 0 * (0 : ℤ)) +
        (0 : ℤ)

end Audit.A2892s57
