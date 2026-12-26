import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9839s1

def stable {V : Type} (e : V → V → Bool) (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, e u v = false

noncomputable def setsOf {V : Type} [Fintype V] (e : V → V → Bool) : Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter (stable e)

noncomputable def weight {V : Type} [Fintype V] (e : V → V → Bool) (x : ℝ) : ℝ :=
  ∑ s ∈ setsOf e, x ^ s.card

def claim_1 : Prop :=
  ∀ N d : ℕ, 0 < d → ∀ e : Fin N → Fin N → Bool,
    (∀ u, e u u = false) → (∀ u v, e u v = e v u) →
    (∀ u, (Finset.univ.filter fun v => e u v = true).card = d) →
    (∃ part : Fin N → Bool, ∀ u v, e u v = true → part u ≠ part v) →
    ∀ x : ℝ, 0 ≤ x → weight e x ≤ (2 * (1 + x) ^ d - 1) ^ ((N : ℝ) / (2 * d))

end Audit.A9839s1
