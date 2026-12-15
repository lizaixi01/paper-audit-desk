import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3559s5

def claim_1 : Prop :=
  ∀ (L M : ℕ) (Q : Polynomial ℂ) (hbar : ℂ),
    Q.Monic → Q.natDegree = M →
      (Q.eval (hbar / 2)) ^ L - (Q.eval (-hbar / 2)) ^ L = 0

end Audit.A3559s5
