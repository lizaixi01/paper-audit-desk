import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9831s1

open Finset

def claim_1 : Prop :=
  ∀ (n s : ℕ), s ≤ n →
    ∃ v : Fin (n.choose s) → Finset (Fin n),
      Function.Injective v ∧
      (∀ A : Finset (Fin n), A.card = s ↔ ∃ i, v i = A) ∧
      (1 < n.choose s →
        ∀ i j : Fin (n.choose s), j.val = (i.val + 1) % (n.choose s) →
        ((v i \ v j) ∪ (v j \ v i)).card = 2)

end Audit.A9831s1
