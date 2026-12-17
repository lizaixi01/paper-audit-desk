import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s13

open Finset

/-- Finite set partitions into exactly p nonempty blocks. -/
noncomputable def partitionsOf {α : Type} [Fintype α] [DecidableEq α]
    (s : Finset α) (p : ℕ) : Finset (Finset (Finset α)) := by
  classical
  exact Finset.univ.filter (fun P =>
    P.card = p ∧ (∀ B ∈ P, B.Nonempty ∧ B ⊆ s) ∧
      ∀ x ∈ s, ∃! B, B ∈ P ∧ x ∈ B)

/-- Ordered injections between the block sets encode the paper's
\mathbb{N}_{p,\ne}^{q} choices. -/
noncomputable def injectiveBlockMaps {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (J : Finset (Finset α)) (I : Finset (Finset β)) :
    Finset ({B // B ∈ J} → {C // C ∈ I}) := by
  classical
  exact Finset.univ.filter (fun f => Function.Injective f)

/-- The right-hand side of (5): sum over partitions of the original vertex sets,
additional-vertex groups, and pairwise-distinct block choices. -/
noncomputable def appendixFiveRhs (m n : ℕ) (v : ℕ → ℕ) (a lam : ℝ) : ℝ := by
  classical
  exact (lam * (v 0 : ℝ)) *
    (∏ i ∈ (Finset.range m).filter (fun i => i ≠ 0), ((1 + lam) ^ (v i) - 1)) *
    ∑ q ∈ Finset.Icc 1 (m - 1),
      ∑ J ∈ partitionsOf (Finset.univ : Finset (Fin (m - 1))) q,
        ∑ p ∈ Finset.Icc q n,
          ∑ I ∈ partitionsOf (Finset.univ : Finset (Fin n)) p,
            ∑ f ∈ injectiveBlockMaps J I,
              (∏ j : {B // B ∈ J}, ((f j).val.card : ℝ) ^ j.val.card) *
                (lam * (∑ i ∈ Finset.range m, (v i : ℝ))) ^ (p - 1) *
                ∏ B ∈ I, (a * (B.card : ℝ)) ^ (B.card - 1)

/-- Proposition formula obtained in Appendix 4.1 after summing over r,
with the closed form from (4) substituted for the left-hand quantity. -/
def claim_1 : Prop :=
  ∀ (m n : ℕ) (v : ℕ → ℕ) (a lam : ℝ),
    2 ≤ m → 0 < n → 0 < a → 0 < lam →
      (lam * (v 0 : ℝ)) *
        (∏ i ∈ (Finset.range m).filter (fun i => i ≠ 0), ((1 + lam) ^ (v i) - 1)) *
        (n : ℝ) ^ (m - 1) *
        (lam * (∑ i ∈ Finset.range m, (v i : ℝ)) + (n : ℝ) * a) ^ (n - 1) =
      appendixFiveRhs m n v a lam

end Audit.A5117s13
