import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S1689

theorem solution : Audit.A1636.claim_2 := by
  intro m n hmn
  exact Nat.le_length_digits_le 10 m n hmn

end Sub.S1689
