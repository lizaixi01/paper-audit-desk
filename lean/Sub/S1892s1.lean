import Mathlib
import Audit.A1892
import Audit.A1892s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1892s1

private lemma length_filter_range (n : Nat) (p : Nat → Bool) :
    ((List.range n).filter p).length = ((Finset.range n).filter (fun x => p x = true)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ]
    congr 1
    cases h : p n <;> simp [h]

private lemma starEdge_eq_true_iff {n : Nat} (k : Nat) (i w : Fin n) :
    Audit.A1892.starEdge k i.val w.val = true ↔ w ≠ i ∧ (i.val < k ∨ w.val < k) := by
  simp only [Audit.A1892.starEdge, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
  exact ⟨fun h => ⟨fun hwi => h.1 (congrArg Fin.val hwi).symm, h.2⟩,
    fun h => ⟨fun hiw => h.1 (Fin.ext hiw.symm), h.2⟩⟩

private lemma graphDegree_eq_kStarDeg (n k : Nat) (i : Fin n) :
    Audit.A1892.graphDegree n (Audit.A1892.starEdge k) i.val = Audit.A1892s1.kStarDeg n k i := by
  unfold Audit.A1892.graphDegree Audit.A1892s1.kStarDeg
  rw [length_filter_range]
  have h1 : ((Finset.range n).filter (fun x => Audit.A1892.starEdge k i.val x = true)).card =
      (Finset.univ.filter (fun w : Fin n => Audit.A1892.starEdge k i.val w.val = true)).card := by
    refine Finset.card_bij (fun a ha => ⟨a, Finset.mem_range.mp (Finset.mem_filter.mp ha).1⟩)
      ?_ ?_ ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
    · intro a₁ _ a₂ _ h
      exact congrArg Fin.val h
    · intro b hb
      exact ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr b.isLt, (Finset.mem_filter.mp hb).2⟩, rfl⟩
  rw [h1]
  exact congrArg Finset.card (Finset.filter_congr (fun w _ => starEdge_eq_true_iff k i w))

theorem solution : Audit.A1892.claim_1 ↔ Audit.A1892s1.claim_1 := by
  constructor
  · intro h n k hn hk hkn i _ hik
    have hi_k : i.val < k := Nat.lt_of_succ_le hik
    rw [← graphDegree_eq_kStarDeg n k i]
    exact h k n i.val hk hkn hi_k
  · intro h k n i hk hkn hi
    have hn : 0 < n := Nat.lt_of_lt_of_le hk hkn
    have hin : i < n := Nat.lt_of_lt_of_le hi hkn
    have hik1 : 1 ≤ i + 1 := Nat.succ_pos i
    have hik2 : i + 1 ≤ k := Nat.succ_le_of_lt hi
    let i' : Fin n := ⟨i, hin⟩
    rw [graphDegree_eq_kStarDeg n k i']
    exact h n k hn hk hkn i' hik1 hik2

end Sub.S1892s1
