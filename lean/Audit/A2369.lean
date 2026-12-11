import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2369

def commuteHasCommonCycle (G : Type) [Group G] : Prop :=
  ∀ x y : G, x*y = y*x → ∃ g : G, ∃ a b : Nat, g^a = x ∧ g^b = y

def oddCore {G : Type} [Group G] (n : Subgroup G) : Prop :=
  Odd (Nat.card n) ∧ ∀ m : Subgroup G, m.Normal → Odd (Nat.card m) → m ≤ n

def claim_1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], commuteHasCommonCycle G →
    (∃ p k : Nat, p.Prime ∧ Nat.card G = p^k ∧
      ∃ g : G, ∀ x : G, ∃ e : Nat, g^e = x) ∨
    (∀ (n : Subgroup G) [n.Normal], oddCore n →
      ∃! g : G ⧸ n, g ≠ 1 ∧ g*g = 1)

end Audit.A2369
