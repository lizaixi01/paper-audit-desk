import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3789s50

def claim_1 : Prop :=
  ∀ {α : Type*} (G : SimpleGraph α) (w : α) (V : ℕ → Set α),
  G.Connected →
  (∀ k : ℕ, ∀ u v : α, u ∈ V k → v ∈ V k → ¬G.Adj u v) →
  (∀ k : ℕ, V 0 = {w}) →
  (∀ k : ℕ, V 1 = {v : α | G.Adj w v}) →
  ∀ k : ℕ, k ≥ 1 → V k = {v : α | ∀ u, G.Adj u v → u ∈ V (k - 1)}

end Audit.A3789s50
