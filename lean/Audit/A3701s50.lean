import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3701s50

def IsBipartitePaper {α : Type*} (G : SimpleGraph α) : Prop :=
  ∃ c : α → Bool, ∀ u v : α, G.Adj u v → c u ≠ c v

def paperVk {α : Type*} (G : SimpleGraph α) (w : α) (k : ℕ) : Set α :=
  {v | G.dist w v = k}

def claim_1 : Prop :=
  ∀ {α : Type*} [Finite α] (G : SimpleGraph α) (w : α) (k : ℕ),
    G.Preconnected →
    IsBipartitePaper G →
    (∀ v : α, (G.neighborSet v).ncard ≤ (G.neighborSet w).ncard) →
    1 ≤ k →
    paperVk G w k = {v | G.neighborSet v ⊆ paperVk G w (k - 1)}

end Audit.A3701s50
