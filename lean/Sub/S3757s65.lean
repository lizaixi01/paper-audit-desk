import Mathlib
import Audit.A3757
import Audit.A3757s65

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3757s65

open Finset SimpleGraph
open scoped Classical

private theorem support_zero (S : Finset ℕ) : (∀ i ∈ S, i = 0) ↔ S.erase 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h i hi
    exact (Finset.mem_erase.mp hi).1 (h i (Finset.mem_erase.mp hi).2)
  · intro h i hi
    by_contra hne
    exact h i (Finset.mem_erase.mpr ⟨hne,hi⟩)

private theorem independence_agrees {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (z : ℝ) :
    Audit.A3757s65.independenceValue G z = Audit.A3757.indPoly G univ z := by
  unfold Audit.A3757s65.independenceValue Audit.A3757.indPoly Audit.A3757.part
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (Finset.filter_congr fun s _ => Iff.rfl)
    fun s _ => (Finset.prod_const z).symm

private theorem bipartite_agrees (a b : ℕ) (z : ℝ) :
    Audit.A3757s65.independenceValue (Audit.A3757s65.completeBetween a b) z =
      Audit.A3757.indPoly (Audit.A3757.completeK a b) univ z := by
  have hg : Audit.A3757s65.completeBetween a b = Audit.A3757.completeK a b := by
    ext i j
    cases i <;> cases j <;> exact Iff.rfl
  rw [hg]
  exact independence_agrees (Audit.A3757.completeK a b) z

set_option maxHeartbeats 100000 in
private theorem observed_agrees (r : Audit.A3757s65.Law) (z : ℝ) :
    Audit.A3757s65.observedValues r z = Audit.A3757.valuesLaw r.val z := by
  ext x
  unfold Audit.A3757s65.observedValues Audit.A3757.valuesLaw
    Audit.A3757.matchesLaw Audit.A3757.normPoly Audit.A3757.deg Audit.A3757.nb
  constructor
  · rintro ⟨V,hV,hdec,G,horder,hfreq,hvalue⟩
    letI : Fintype V := hV
    letI : DecidableEq V := hdec
    exact ⟨V,hV,hdec,G,⟨horder,hfreq⟩,
      (congrArg (fun t : ℝ => t ^ (1 / (Fintype.card V : ℝ))) (independence_agrees G z)).symm.trans hvalue⟩
  · rintro ⟨V,hV,hdec,G,⟨horder,hfreq⟩,hvalue⟩
    letI : Fintype V := hV
    letI : DecidableEq V := hdec
    exact ⟨V,hV,hdec,G,horder,hfreq,
      (congrArg (fun t : ℝ => t ^ (1 / (Fintype.card V : ℝ))) (independence_agrees G z)).trans hvalue⟩

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3757.claim_65 ↔ Audit.A3757s65.claim_1 := by
  unfold Audit.A3757.claim_65 Audit.A3757s65.claim_1 Audit.A3757.lawRec Audit.A3757.extremes
  constructor
  · intro first z hz
    obtain ⟨F,hr,hg⟩ := first z hz
    refine ⟨F,fun r h => (hr r).1 ((support_zero _).mp h),?_,?_⟩
    · intro r a b ⟨ha,hmin⟩ ⟨hb,hmax⟩
      have h := (hr r).2 a b ⟨ha,hb,fun i hi => ⟨hmin hi,hmax hi⟩⟩
      dsimp only
      rw [bipartite_agrees]
      exact h
    · intro r h
      rw [observed_agrees]
      exact hg r.val ⟨r.property,h⟩
  · intro second z hz
    obtain ⟨F,base,steps,greatest⟩ := second z hz
    refine ⟨F,?_,?_⟩
    · intro r
      refine ⟨fun h => base r ((support_zero _).mpr h),?_⟩
      intro a b ⟨ha,hb,hord⟩
      have h := steps r a b ⟨ha,fun i hi => (hord i hi).1⟩ ⟨hb,fun i hi => (hord i hi).2⟩
      dsimp only at h
      rw [bipartite_agrees] at h
      exact h
    · intro ρ h
      have hgreat := greatest ⟨ρ,h.1⟩ h.2
      rw [observed_agrees] at hgreat
      exact hgreat

end Sub.S3757s65
