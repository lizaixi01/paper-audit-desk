import Mathlib
import Audit.A2581
import Audit.A2581s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2581s3

private theorem partition_iff (n : ℕ) :
    Audit.A2581s3.EveryTwoPartPartitionContainsPythagoreanTriple n ↔ ¬ Audit.A2581.Two n := by
  classical
  constructor
  · intro hall ⟨f, hf⟩
    let S : Set ℕ := Set.Icc 1 n ∩ {i | f i = true}
    have hs : S ⊆ Set.Icc 1 n := fun _ h => h.1
    have off (x : ℕ) (hx : x ∈ Set.Icc 1 n \ S) : f x = false := by
      cases hc : f x
      · rfl
      · exact (hx.2 ⟨hx.1,hc⟩).elim
    rcases hall S hs with ⟨a,b,c,ha,hb,hc,hsa,hsb,hsc,he⟩ | ⟨a,b,c,ha,hb,hc,hsa,hsb,hsc,he⟩
    · exact hf a b c ⟨⟨ha,hb,hc,he⟩,hsa.1.2,hsb.1.2,hsc.1.2⟩
        ⟨hsa.2.trans hsb.2.symm,hsb.2.trans hsc.2.symm⟩
    · exact hf a b c ⟨⟨ha,hb,hc,he⟩,hsa.1.2,hsb.1.2,hsc.1.2⟩
        ⟨(off a hsa).trans (off b hsb).symm,(off b hsb).trans (off c hsc).symm⟩
  · intro h S _
    by_contra hn
    let f (i : ℕ) : Bool := if i ∈ S then true else false
    have on (i : ℕ) : f i = true ↔ i ∈ S := by
      constructor
      · intro hi
        by_contra hs
        have he : f i = false := ite_eq_right hs
        exact Bool.false_ne_true (he.symm.trans hi)
      · exact fun hs => ite_eq_left hs
    apply h
    refine ⟨f, ?_⟩
    intro a b c ⟨⟨ha,hb,hc,hpy⟩,ua,ub,uc⟩ ⟨hab,hbc⟩
    by_cases hf : f a = true
    · exact hn (Or.inl ⟨a,b,c,ha,hb,hc,(on a).mp hf,(on b).mp (hab.symm.trans hf),
        (on c).mp (hbc.symm.trans (hab.symm.trans hf)),hpy⟩)
    · have hb' : b ∉ S := fun hmem => hf (hab.trans ((on b).mpr hmem))
      have hc' : c ∉ S := fun hmem => hf (hab.trans (hbc.trans ((on c).mpr hmem)))
      exact hn (Or.inr ⟨a,b,c,ha,hb,hc,⟨⟨ha,ua⟩,fun hmem => hf ((on a).mpr hmem)⟩,
        ⟨⟨hb,ub⟩,hb'⟩,⟨⟨hc,uc⟩,hc'⟩,hpy⟩)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A2581.claim_3 ↔ Audit.A2581s3.claim_1 := by
  constructor
  · intro h n hn hf m hnm
    exact (partition_iff m).mpr (h n hn ((partition_iff n).mp hf) m hnm)
  · intro h n hn hf m hnm
    exact (partition_iff m).mp (h n hn ((partition_iff n).mpr hf) m hnm)

end Sub.S2581s3
