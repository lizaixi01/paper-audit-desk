import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3757s50

def layer {α : Type} (G : SimpleGraph α) (w : α) (k : ℕ) : Set α :=
  {v | G.dist w v = k}

def claim_1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
    (G : SimpleGraph α) (w : α) (k : ℕ),
    1 ≤ k → G.Connected →
    (∃ c : α → Bool, ∀ ⦃u v : α⦄, G.Adj u v → c u ≠ c v) →
    layer G w k = {v | G.neighborSet v ⊆ layer G w (k - 1)}

end Audit.A3757s50
