import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9839s2

def stable {V : Type} (e : V → V → Bool) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, e u v = false

noncomputable def setsOf {V : Type} [Fintype V] (e : V → V → Bool) : Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter (stable e)

noncomputable def weight {V : Type} [Fintype V] (e : V → V → Bool) (x : ℝ) : ℝ :=
  ∑ s ∈ setsOf e, x ^ s.card

def copies (k d : ℕ) (u v : Fin k × Bool × Fin d) : Bool :=
  decide (u.1 = v.1 ∧ u.2.1 ≠ v.2.1)

def claim_1 : Prop :=
  ∀ k d : ℕ, 0 < d →
    (setsOf (copies k d)).card = (2 ^ (d+1) - 1) ^ k ∧
    ∀ x : ℝ, 0 ≤ x → weight (copies k d) x = (2 * (1 + x) ^ d - 1) ^ k

end Audit.A9839s2
