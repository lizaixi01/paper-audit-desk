import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s4

open scoped BigOperators

private def partitionFamilies (m q : ℕ) : Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter fun P =>
    P.card = q ∧
      (∀ B ∈ P, B.Nonempty) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ i : Fin m, ∃ B ∈ P, i ∈ B)

def claim_1 : Prop :=
  ∀ (m n p : ℕ) (x : ℕ → ℝ),
    (∑ q ∈ Finset.Icc 1 (min (m - 1) n),
      ∑ P ∈ partitionFamilies (m - 1) q,
        ∑ s ∈ (Finset.univ : Finset (Fin q → Fin p)).filter
            (fun s => Function.Injective s),
          ∏ k : Fin q, x (s k) ^ ((P.toList.getD k.val ∅).card)) =
      (∑ j ∈ Finset.range n, x j) ^ (m - 1)

end Audit.A5117s4
