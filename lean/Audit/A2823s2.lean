import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2823s2

def claim_1 : Prop :=
  ∀ (q : ℕ) (_hq : ∃ p r : ℕ, p.Prime ∧ 0 < r ∧ q = p ^ r)
    (F : Type) [Field F] [Fintype F] (_hF : Fintype.card F = q)
    (k m : ℕ) (_hk : 0 < k) (_hm : 0 < m)
    (M N : Matrix (Fin k) (Fin m) F),
    Matrix.trace (M * N.transpose) =
      ∑ i : Fin m, ∑ j : Fin k, M j i * N j i

end Audit.A2823s2
