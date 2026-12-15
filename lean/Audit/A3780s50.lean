import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3780s50

def Walk {α : Type} (G : SimpleGraph α) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | k + 1, a, c => ∃ b, Walk G k a b ∧ G.Adj b c

noncomputable def distG {α : Type} (G : SimpleGraph α) (a b : α) : ℕ :=
  sInf {n | Walk G n a b}

def Vk {α : Type} (G : SimpleGraph α) (w : α) (k : ℕ) : Set α :=
  {v | distG G w v = k}

noncomputable def claim_1 : Prop :=
  ∀ (α : Type) (G : SimpleGraph α) (w : α) (k : ℕ),
    Vk G w k = {v | ∀ u, G.Adj v u → u ∈ Vk G w (k - 1)}

end Audit.A3780s50
