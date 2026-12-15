import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3461s16

noncomputable def hypercubeAdj (n : ℕ) : (Fin n → Bool) → (Fin n → Bool) → Prop :=
  fun x y => ∃ i : Fin n, x i ≠ y i ∧ ∀ j : Fin n, j ≠ i → x j = y j

noncomputable def totalDomNum {V : Type} (adj : V → V → Prop) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ ∀ v : V, ∃ w ∈ S, adj v w}

def claim_1 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    totalDomNum (hypercubeAdj (2 ^ k + 1)) = 2 ^ (2 ^ k - k + 1) ∧
    totalDomNum (hypercubeAdj (2 ^ k)) = 2 ^ (2 ^ k - k)

end Audit.A3461s16
