import Mathlib
import Audit.A3770
import Audit.A3770s57

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s57

open Finset Matrix Polynomial SimpleGraph

private theorem clique_count {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (j : ℕ) :
    (G.cliqueFinset j).card = Nat.card {s : Finset V // G.IsNClique j s} := by
  calc
    (G.cliqueFinset j).card = Nat.card {s : Finset V // s ∈ G.cliqueFinset j} :=
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe (G.cliqueFinset j))).symm
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_cliqueFinset_iff)

private noncomputable def rootSum (n r : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 2 r, ((j : ℝ) - 1) *
    (Nat.card {s : Finset (Fin n) // (SimpleGraph.turanGraph n r).IsNClique j s} : ℝ) * x ^ (r - j)

private theorem sum_agrees (n r : ℕ) (x : ℝ) :
    Audit.A3770.clSum (SimpleGraph.turanGraph n r) r x = rootSum n r x := by
  unfold Audit.A3770.clSum Audit.A3770.kc rootSum
  exact Finset.sum_congr rfl fun j _ => by rw [clique_count]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3770.claim_57 ↔ Audit.A3770s57.claim_1 := by
  unfold Audit.A3770.claim_57 Audit.A3770s57.claim_1
  constructor
  · intro first n r hr hn x
    letI : NeZero n := ⟨(hr.trans_le hn).ne'⟩
    change _ ↔ x ^ r - rootSum n r x = 0
    rw [sub_eq_zero, ← sum_agrees]
    exact first n r hr hn x
  · intro second n _ r hr hn x
    have h := second n r hr hn x
    change _ ↔ x ^ r - rootSum n r x = 0 at h
    rw [sub_eq_zero, ← sum_agrees] at h
    exact h

end Sub.S3770s57
