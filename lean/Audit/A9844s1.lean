import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9844s1

def claim_1 : Prop :=
  ∀ q : ℕ, 3 ≤ q →
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (f g : Fin n → Fin q),
      (∀ u v, G.Adj u v → f u ≠ f v ∧ g u ≠ g v) ∧
      ¬ ∃ side : Fin n → Bool,
        ∀ u v, G.Adj u v → (f u = g v ∨ g u = f v) → side u ≠ side v

end Audit.A9844s1
