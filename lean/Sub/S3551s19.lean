import Mathlib
import Audit.A3551
import Audit.A3551s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3551s19

open scoped Classical

set_option maxHeartbeats 100000 in
private theorem degree_count {n : ℕ} (A : Finset (Finset (Fin n))) (S : Finset (Fin n)) :
    (Audit.A3551s19.GraphNeighbourhood A S).card =
      (A.filter fun e => S ⊆ e).card := by
  unfold Audit.A3551s19.GraphNeighbourhood
  apply Finset.card_image_of_injOn
  intro e he f hf diff
  have h₁ := (Finset.mem_filter.mp he).2
  have h₂ := (Finset.mem_filter.mp hf).2
  calc
    e = (e \ S) ∪ S := (Finset.sdiff_union_of_subset h₁).symm
    _ = (f \ S) ∪ S := congrArg (fun t : Finset (Fin n) => t ∪ S) diff
    _ = f := Finset.sdiff_union_of_subset h₂

private theorem vertex_count {n : ℕ} (A : Finset (Finset (Fin n))) (x : Fin n) :
    (Audit.A3551s19.GraphNeighbourhood A {x}).card =
      (A.filter fun e => x ∈ e).card := by
  rw [degree_count]
  exact congrArg Finset.card (Finset.filter_congr (fun _ _ => Finset.singleton_subset_iff))

private theorem pair_count {n : ℕ} (A : Finset (Finset (Fin n))) (x y : Fin n) :
    (Audit.A3551s19.GraphNeighbourhood A {x,y}).card =
      (A.filter fun e => x ∈ e ∧ y ∈ e).card := by
  rw [degree_count]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]

private theorem coverage {n : ℕ} (M : Finset (Finset (Fin n))) (a : ℝ) :
    ((Finset.univ \ M.biUnion id).card : ℝ) ≤ a * (n : ℝ) ↔
      (n : ℝ) - a * (n : ℝ) ≤ ((Audit.A3551s19.CoveredVertices M).card : ℝ) := by
  unfold Audit.A3551s19.CoveredVertices
  have hn : (M.biUnion id).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Nat.cast_sub hn, sub_le_comm]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3551.claim_19 ↔ Audit.A3551s19.claim_1 := by
  unfold Audit.A3551.claim_19 Audit.A3551s19.claim_1
  constructor
  · intro first k hk a ha
    obtain ⟨b, hb, proceed⟩ := first k hk a ha
    refine ⟨b, hb, ?_⟩
    intro D n A uniform degree codegree
    have hdegree x := degree x
    have hcodegree x y h := codegree x y h
    have h₁ x : (1-b)*(D:ℝ) ≤ ((A.filter fun e => x ∈ e).card : ℝ) ∧
        ((A.filter fun e => x ∈ e).card : ℝ) ≤ (1+b)*(D:ℝ) := by
      rw [← vertex_count A x]
      exact hdegree x
    have h₂ x y (h : x ≠ y) : ((A.filter fun e => x ∈ e ∧ y ∈ e).card : ℝ) < b*(D:ℝ) := by
      rw [← pair_count A x y]
      exact hcodegree x y h
    obtain ⟨M, hM, matching, bound⟩ := proceed D n A uniform h₁ h₂
    exact ⟨M, matching, hM, (coverage M a).1 bound⟩
  · intro second k hk a ha
    obtain ⟨b, hb, proceed⟩ := second k hk a ha
    refine ⟨b, hb, ?_⟩
    intro D n A uniform degree codegree
    have h₁ x : (1-b)*(D:ℝ) ≤ ((Audit.A3551s19.GraphNeighbourhood A {x}).card : ℝ) ∧
        ((Audit.A3551s19.GraphNeighbourhood A {x}).card : ℝ) ≤ (1+b)*(D:ℝ) := by
      rw [vertex_count A x]
      exact degree x
    have h₂ x y (h : x ≠ y) : ((Audit.A3551s19.GraphNeighbourhood A {x,y}).card : ℝ) < b*(D:ℝ) := by
      rw [pair_count A x y]
      exact codegree x y h
    obtain ⟨M, matching, hM, bound⟩ := proceed D n A uniform h₁ h₂
    exact ⟨M, hM, matching, (coverage M a).2 bound⟩

end Sub.S3551s19
