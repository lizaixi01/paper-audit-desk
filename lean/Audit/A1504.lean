import Mathlib

set_option autoImplicit false

namespace Audit.A1504

def claim_1 : Prop :=
  ∀ {K : Type} [Field K] (t x1 x2 x3 x4 : K), t ≠ 0 →
    (t ^ 6 * x1) + (t ^ 6 * x1) ^ 2 * (t⁻¹ ^ 6 * x2) +
        (t ^ 3 * x3) ^ 2 + (t ^ 2 * x4) ^ 3 =
      t ^ 6 * (x1 + x1 ^ 2 * x2 + x3 ^ 2 + x4 ^ 3)

end Audit.A1504
