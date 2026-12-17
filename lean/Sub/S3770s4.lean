import Mathlib
import Audit.A3770
import Audit.A3770s4

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3770s4

open Finset Matrix SimpleGraph

private theorem clique_count (n r j : ℕ) :
    ((turanGraph n r).cliqueFinset j).card =
      Nat.card {s : Finset (Fin n) // (turanGraph n r).IsNClique j s} := by
  let G := turanGraph n r
  calc
    (G.cliqueFinset j).card = Nat.card {s : Finset (Fin n) // s ∈ G.cliqueFinset j} :=
      (Nat.card_eq_fintype_card.trans (Fintype.card_coe (G.cliqueFinset j))).symm
    _ = _ := Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_cliqueFinset_iff)

private theorem root_agrees (n r : ℕ) (x : ℝ) :
    x ^ r = Audit.A3770.clSum (turanGraph n r) r x ↔
      x ^ r - Audit.A3770s4.rootSum n r x = 0 := by
  have hs : Audit.A3770.clSum (turanGraph n r) r x = Audit.A3770s4.rootSum n r x := by
    unfold Audit.A3770.clSum Audit.A3770.kc Audit.A3770s4.rootSum
    exact Finset.sum_congr rfl fun j _ => by rw [clique_count]
  rw [sub_eq_zero, hs]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3770.claim_4 ↔ Audit.A3770s4.claim_1 := by
  unfold Audit.A3770.claim_4 Audit.A3770s4.claim_1
  constructor
  · intro first n r hr hn
    letI : NeZero n := ⟨(hr.trans_le hn).ne'⟩
    let E := ((turanGraph n r).isHermitian_adjMatrix ℝ).eigenvalues
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin n)).Nonempty) E
    have heq : Audit.A3770.mu (turanGraph n r) = E i := hi
    have h := first n r hr hn
    refine ⟨i,fun j => (Finset.le_sup' E (Finset.mem_univ j)).trans_eq heq, ?_, ?_⟩
    · change E i ^ r - Audit.A3770s4.rootSum n r (E i) = 0
      rw [← heq]
      exact (root_agrees n r _).mp h.1
    · intro x hx
      change x ≤ E i
      rw [← heq]
      exact h.2 ((root_agrees n r x).mpr hx)
  · intro second n _ r hr hn
    let E := ((turanGraph n r).isHermitian_adjMatrix ℝ).eigenvalues
    obtain ⟨i,hmax,hroot,hall⟩ := second n r hr hn
    have heq : Audit.A3770.mu (turanGraph n r) = E i := le_antisymm
      (Finset.sup'_le Finset.univ_nonempty E fun j _ => hmax j)
      (Finset.le_sup' E (Finset.mem_univ i))
    constructor
    · change Audit.A3770.mu (turanGraph n r) ^ r =
        Audit.A3770.clSum (turanGraph n r) r (Audit.A3770.mu (turanGraph n r))
      rw [heq]
      exact (root_agrees n r _).mpr hroot
    · intro x hx
      rw [heq]
      exact hall x ((root_agrees n r x).mp hx)

end Sub.S3770s4
