import Mathlib
import Audit.A2535
import Audit.A2535s3

set_option autoImplicit false

namespace Sub.S2535s3

theorem solution : Audit.A2535.claim_3 ↔ Audit.A2535s3.claim_1 := by
  have key : ∀ n : ℕ, (¬ Audit.A2535.Two n) ↔ Audit.A2535s3.AllPartitionsContainPythagoreanTriple n := by
    intro n
    constructor
    · intro hnot p1 p2 hp
      by_contra hcon
      push_neg at hcon
      apply hnot
      refine ⟨fun i => if i ∈ p1 then true else false, ?_⟩
      intro a b c htrip heq
      have haU : a ∈ p1 ∪ p2 := by
        rw [hp.1]
        exact Finset.mem_Icc.mpr ⟨htrip.1.1, htrip.2.1⟩
      have hbU : b ∈ p1 ∪ p2 := by
        rw [hp.1]
        exact Finset.mem_Icc.mpr ⟨htrip.1.2.1, htrip.2.2.1⟩
      have hcU : c ∈ p1 ∪ p2 := by
        rw [hp.1]
        exact Finset.mem_Icc.mpr ⟨htrip.1.2.2.1, htrip.2.2.2⟩
      by_cases ha1 : a ∈ p1 <;> by_cases hb1 : b ∈ p1 <;> by_cases hc1 : c ∈ p1
      · exact hcon.1 ⟨a, ha1, b, hb1, c, hc1, htrip.1⟩
      · simp [ha1, hb1, hc1] at heq
      · simp [ha1, hb1, hc1] at heq
      · simp [ha1, hb1, hc1] at heq
      · simp [ha1, hb1, hc1] at heq
      · simp [ha1, hb1, hc1] at heq
      · simp [ha1, hb1, hc1] at heq
      · exact hcon.2 ⟨a, (Finset.mem_union.mp haU).resolve_left ha1, b, (Finset.mem_union.mp hbU).resolve_left hb1, c, (Finset.mem_union.mp hcU).resolve_left hc1, htrip.1⟩
    · intro hall htwo
      obtain ⟨f, hf⟩ := htwo
      have hpart : Audit.A2535s3.IsPartitionIntoTwoParts n ((Finset.Icc 1 n).filter (fun i => f i = true)) ((Finset.Icc 1 n).filter (fun i => f i = false)) := by
        refine ⟨?_, ?_⟩
        · ext i
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · intro h
            rcases h with ⟨hi, _⟩ | ⟨hi, _⟩ <;> exact hi
          · intro hi
            by_cases hfi : f i = true
            · exact Or.inl ⟨hi, hfi⟩
            · have hff : f i = false := by simpa using hfi
              exact Or.inr ⟨hi, hff⟩
        · rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_filter] at hi1 hi2
          exact absurd (hi1.2.symm.trans hi2.2) (by decide)
      have hcontains := hall _ _ hpart
      rcases hcontains with ⟨a, ha, b, hb, c, hc, hpy⟩ | ⟨a, ha, b, hb, c, hc, hpy⟩
      · have ha2 := Finset.mem_filter.mp ha
        have hb2 := Finset.mem_filter.mp hb
        have hc2 := Finset.mem_filter.mp hc
        have htrip : Audit.A2535.Trip n a b c := ⟨hpy, (Finset.mem_Icc.mp ha2.1).2, (Finset.mem_Icc.mp hb2.1).2, (Finset.mem_Icc.mp hc2.1).2⟩
        exact hf a b c htrip ⟨by rw [ha2.2, hb2.2], by rw [hb2.2, hc2.2]⟩
      · have ha2 := Finset.mem_filter.mp ha
        have hb2 := Finset.mem_filter.mp hb
        have hc2 := Finset.mem_filter.mp hc
        have htrip : Audit.A2535.Trip n a b c := ⟨hpy, (Finset.mem_Icc.mp ha2.1).2, (Finset.mem_Icc.mp hb2.1).2, (Finset.mem_Icc.mp hc2.1).2⟩
        exact hf a b c htrip ⟨by rw [ha2.2, hb2.2], by rw [hb2.2, hc2.2]⟩
  constructor
  · intro hclaim3 n hn hall m hm
    exact (key m).mp (hclaim3 n hn ((key n).mpr hall) m hm)
  · intro hclaim1 n hn hnot m hm
    exact (key m).mpr (hclaim1 n hn ((key n).mp hnot) m hm)

end Sub.S2535s3
