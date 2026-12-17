import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s14

/-- The tree-enumeration fact used in the proof of Theorem 3: for a nonempty
finite set of additional labelled vertices I, Cayley's formula gives |I|^(|I|-2)
trees. We represent I by Fin n and count simple graphs that are trees. -/
def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → by
    classical
    exact Fintype.card {G : SimpleGraph (Fin n) // G.IsTree} = n ^ (n - 2)

end Audit.A5117s14
