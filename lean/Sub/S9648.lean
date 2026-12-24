import Mathlib
import Audit.A9258

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9648

lemma aux634_sum_boolNat {ι : Type*} [Fintype ι] (z : ι → Bool) :
    (∑ j, Audit.A9258.boolNat (z j)) =
      (Finset.univ.filter (fun j => z j = true)).card := by
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases hz : z j <;> simp [Audit.A9258.boolNat, hz]

lemma aux634_sum_inc {ι : Type*} [Fintype ι] (a z : ι → Bool) :
    (∑ j, Audit.A9258.boolNat (a j) * Audit.A9258.boolNat (z j)) =
      ((Finset.univ.filter (fun j => z j = true)).filter
        (fun j => a j = true)).card := by
  rw [Finset.card_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  cases ha : a j <;> cases hz : z j <;> simp [Audit.A9258.boolNat, ha, hz]

lemma aux634_filter_decide_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) :
    Finset.univ.filter (fun j => decide (j ∈ S) = true) = S := by
  ext j
  simp

theorem prove_claim_1 : Audit.A9258.claim_1 := by
  intro H
  classical
  constructor
  · apply le_antisymm
    · -- matchingNumber ≤ matchingILPValue
      unfold Audit.A9258.matchingNumber Audit.A9258.matchingILPValue
      apply Finset.sup_le
      intro b hb
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hb
      simp only [id_eq]
      have hSsub : Audit.A9258.isMatchingSubset H S :=
        (Finset.mem_filter.mp hS).2
      have hbound : BddAbove {k : ℕ | ∃ z : Fin H.edgeCount → Bool,
          Audit.A9258.matchingFeasible H z ∧
          k = ∑ j, Audit.A9258.boolNat (z j)} := by
        refine ⟨H.edgeCount, ?_⟩
        rintro k ⟨z, -, rfl⟩
        calc (∑ j, Audit.A9258.boolNat (z j))
            ≤ ∑ _j : Fin H.edgeCount, 1 := by
              apply Finset.sum_le_sum
              intro j _
              cases z j <;> simp [Audit.A9258.boolNat]
          _ = H.edgeCount := by simp
      apply le_csSup hbound
      refine ⟨fun j => decide (j ∈ S), ?_, ?_⟩
      · intro i
        rw [aux634_sum_inc, aux634_filter_decide_mem]
        exact hSsub i
      · rw [aux634_sum_boolNat, aux634_filter_decide_mem]
    · -- matchingILPValue ≤ matchingNumber
      unfold Audit.A9258.matchingNumber Audit.A9258.matchingILPValue
      apply csSup_le
      · refine ⟨0, fun _ => false, ?_, ?_⟩
        · intro i
          simp [Audit.A9258.boolNat]
        · simp [Audit.A9258.boolNat]
      · rintro k ⟨z, hzfeas, rfl⟩
        rw [aux634_sum_boolNat]
        refine Finset.le_sup (f := id) ?_
        apply Finset.mem_image.mpr
        refine ⟨Finset.univ.filter (fun j => z j = true), ?_, rfl⟩
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro i
        have h := hzfeas i
        rw [aux634_sum_inc] at h
        exact h
  · -- transversalNumber = transversalILPValue: the two sets are equal
    unfold Audit.A9258.transversalNumber Audit.A9258.transversalILPValue
    congr 1
    ext k
    constructor
    · rintro ⟨T, hT, rfl⟩
      refine ⟨fun i => decide (i ∈ T), ?_, ?_⟩
      · intro j
        obtain ⟨i, hiT, hij⟩ := hT j
        have hsum : (∑ i, Audit.A9258.boolNat (H.incidence i j) *
            Audit.A9258.boolNat (decide (i ∈ T))) =
            ((Finset.univ.filter (fun i => decide (i ∈ T) = true)).filter
              (fun i => H.incidence i j = true)).card :=
          aux634_sum_inc _ _
        rw [hsum, aux634_filter_decide_mem]
        have hmem : i ∈ T.filter (fun i => H.incidence i j = true) :=
          Finset.mem_filter.mpr ⟨hiT, hij⟩
        exact Finset.card_pos.mpr ⟨i, hmem⟩
      · rw [aux634_sum_boolNat, aux634_filter_decide_mem]
    · rintro ⟨w, hwfeas, rfl⟩
      refine ⟨Finset.univ.filter (fun i => w i = true), ?_, ?_⟩
      · intro j
        have h := hwfeas j
        rw [aux634_sum_inc] at h
        have hpos : 0 < ((Finset.univ.filter (fun i => w i = true)).filter
            (fun i => H.incidence i j = true)).card := h
        obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
        obtain ⟨hiw, hij⟩ := Finset.mem_filter.mp hi
        exact ⟨i, hiw, hij⟩
      · rw [aux634_sum_boolNat]

end Sub.S9648
