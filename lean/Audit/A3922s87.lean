import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3922s87

-- The remark: for fixed q - n (a constant c), when q is sufficiently large,
-- any word u with d(u) = k + 1 and 2 < k < q - 3 cannot be a deep hole.
-- Since u is a deep hole iff the associated subset sum has a solution,
-- the statement is that no b in the field admits a k-element subset
-- of D summing to b.

def claim_1 : Prop :=
  ∀ c : ℕ, ∃ Q : ℕ,
    ∀ (F : Type) [Fintype F] [Field F],
      Q < Fintype.card F →
      ∀ D : Finset F, Fintype.card F - D.card = c →
      ∀ k : ℕ, 2 < k ∧ k + 3 < Fintype.card F →
      ∀ b : F,
        ¬ ∃ s : Finset F, s ⊆ D ∧ s.card = k ∧ ∑ x ∈ s, x = b

end Audit.A3922s87
