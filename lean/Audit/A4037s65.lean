import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.Defs

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4037s65

-- Section 3 identifies the binary trace in the prime subfield of GF(4).
def tr65 {K : Type} [Field K] (x : K) := x + x^2

-- The identity after Theorem 15 is coordinatewise. As printed, both
-- occurrences inside the trace are ωu. The two outside factors differ.
def claim_1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K = 4 →
    ∀ ω : K, ω^2 = ω + 1 →
      ∀ u : K, ω * tr65 (ω * u) + ω^2 * tr65 (ω * u) = u

end Audit.A4037s65
