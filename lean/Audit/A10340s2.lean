import Mathlib.Data.Finset.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10340s2

-- arXiv:1005.5171v1, Lemma 4.4 (pp. 10–11). Page 3 assumes n sufficiently large.
-- Definition 4.1 quantifies over ordered pairs of disjoint sets.
-- [REPAIR] The stated edge count n − 2k + 1 can be negative for unrestricted k.
-- Use (n + 1) ∸ (2k), which gives the stated count whenever nonnegative and
-- a one-vertex path otherwise. The DFS bound on p. 11 permits taking an initial segment.
def claim_1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ k : ℕ, ∀ E : Fin n → Fin n → Prop,
    (∀ u v, E u v → ¬ E v u) →
    (∀ A B : Finset (Fin n), Disjoint A B → k ≤ A.card → k ≤ B.card →
      ∃ a ∈ A, ∃ b ∈ B, E a b) →
    let m := n + 1 - 2 * k
    ∃ p : Fin (m + 1) → Fin n,
      Function.Injective p ∧ ∀ i : Fin m, E (p i.castSucc) (p i.succ)

end Audit.A10340s2
