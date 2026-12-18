import Mathlib.Algebra.Ring.Parity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4832s29

/-- Proposition 1.3, well-definedness on the stated range (p. 2) of arXiv:2404.07500v3:
For every t ≥ 0 and positive odd l, the stated group Z_{2l} × Z_{2^{t-1}} of order n = 2^t l
has a well-defined positive integer factor order k = 2^{t-1} with (2l) * k = 2^t * l. -/
def claim_1 : Prop :=
  ∀ (t l : ℕ), Odd l → 0 < l → ∃ k : ℕ, 0 < k ∧ (2 * l) * k = 2 ^ t * l

end Audit.A4832s29
