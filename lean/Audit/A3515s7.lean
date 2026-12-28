import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3515s7

def c4Colorings (q : ℕ) : ℤ :=
  (Fintype.card {c : Fin 4 → Fin q //
    c 0 ≠ c 1 ∧ c 1 ≠ c 2 ∧ c 2 ≠ c 3 ∧ c 3 ≠ c 0} : ℤ)

def claim_1 : Prop :=
  ∀ q : ℕ, c4Colorings q =
    1 * (q : ℤ) ^ 4 - 4 * (q : ℤ) ^ 3 + 6 * (q : ℤ) ^ 2 - 3 * (q : ℤ)

end Audit.A3515s7
