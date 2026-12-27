import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9860s1

open scoped Classical

def avoids1342 {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧
      p a < p d ∧ p d < p b ∧ p b < p c

noncomputable def count1342 (n : ℕ) : ℕ :=
  Fintype.card {p : Equiv.Perm (Fin n) // avoids1342 p}

def claim_1 : Prop :=
  ∀ n : ℕ, count1342 n < 8 ^ n

end Audit.A9860s1
