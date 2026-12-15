import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3522s7

def IsRNet (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) (S : Finset V) : Prop :=
  ∀ v : V, ∃ w ∈ S, G.dist w v ≤ r

def claim_1 : Prop :=
  ∀ (n r : ℕ), 0 < n → 0 < r →
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.Connected →
        ∃ S : Finset V, IsRNet V G r S ∧ (S.card : ℤ) ≤ ⌈(n : ℚ) / (r + 1)⌉

end Audit.A3522s7
