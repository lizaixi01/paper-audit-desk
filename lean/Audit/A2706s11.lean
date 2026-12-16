import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2706s11

def singerCycleGroup {G : Type*} [Group G] (α : G) : Subgroup G :=
  Subgroup.closure {α}

def claim_1 : Prop :=
  ∀ (n q : ℕ) (G : Type*) [Group G] (α : G),
    orderOf α = q ^ n - 1 →
    IsCyclic (singerCycleGroup α) ∧
      Nat.card (singerCycleGroup α) = q ^ n - 1 ∧
      ∀ i : ℕ, i ≤ q ^ n - 2 →
        (α ^ i ∈ singerCycleGroup α ∧
          ∃ j : ℕ, j ≤ q ^ n - 2 ∧ α ^ j = α ^ i)

end Audit.A2706s11
