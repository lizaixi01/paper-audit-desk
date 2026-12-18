import Audit.A4346
import Audit.A4346s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4346s18

open Finset
open scoped symmDiff Classical

theorem rootBridge {n : ℕ} (f : Finset (Fin n) → ℝ) :
    Audit.A4346.RootsFn f ↔ Audit.A4346s18.rootedNegative f := by
  unfold Audit.A4346.RootsFn Audit.A4346.SimplyRooted Audit.A4346.RootedIn Audit.A4346s18.rootedNegative
  constructor
  · intro h A hf
    obtain ⟨i,hi,hroot⟩ := h A (mem_filter.mpr ⟨mem_univ _,hf⟩)
    exact ⟨i,hi,fun B hBi hBA => (mem_filter.mp (hroot B hBA hBi)).2⟩
  · intro h A hA
    obtain ⟨i,hi,hroot⟩ := h A (mem_filter.mp hA).2
    exact ⟨i,hi,fun B hBA hBi => mem_filter.mpr ⟨mem_univ _,hroot B hBi hBA⟩⟩

theorem toggleErase {n : ℕ} (i : Fin n) (A : Finset (Fin n)) (hi : i ∈ A) :
    Audit.A4346.toggle i A = A.erase i := by
  unfold Audit.A4346.toggle
  rw [Finset.symmDiff_def, Finset.sdiff_singleton_eq_erase,
    Finset.sdiff_eq_empty_iff_subset.mpr (Finset.singleton_subset_iff.mpr hi), Finset.union_empty]

theorem edgeBridge {n : ℕ} (f : Finset (Fin n) → ℝ) (i : Fin n) :
    (∑ A : Finset (Fin n), Audit.A4346.upward (-f) i A) =
      ((Audit.A4346s18.positives f i).card : ℝ) := by
  let U : Finset (Finset (Fin n)) := univ.filter
    (fun A => i ∈ A ∧ (-f) A = -1 ∧ (-f) (Audit.A4346.toggle i A) = 1)
  have hs : (∑ A : Finset (Fin n), Audit.A4346.upward (-f) i A) = (U.card : ℝ) := by
    unfold Audit.A4346.upward U
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : U.card = (Audit.A4346s18.positives f i).card := by
    refine Finset.card_bij' (s := U) (t := Audit.A4346s18.positives f i)
      (fun A _ => A.erase i) (fun A _ => insert i A) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hi,hp,ht⟩ := (mem_filter.mp hA).2
      unfold Audit.A4346s18.positives
      refine mem_filter.mpr ⟨mem_univ _,notMem_erase _ _,?_,?_⟩
      · rw [← toggleErase i A hi]
        exact neg_eq_iff_eq_neg.mp ht
      · rw [insert_erase hi]
        exact neg_inj.mp hp
    · intro A hA
      obtain ⟨hi,hl,hh⟩ := (mem_filter.mp hA).2
      have hi' : i ∈ insert i A := mem_insert_self _ _
      unfold U
      refine mem_filter.mpr ⟨mem_univ _,hi',?_,?_⟩
      · exact congrArg Neg.neg hh
      · rw [toggleErase i (insert i A) hi', erase_insert hi]
        change -f A = 1
        rw [hl, neg_neg]
    · intro A hA
      exact insert_erase (mem_filter.mp hA).2.1
    · intro A hA
      exact erase_insert (mem_filter.mp hA).2.1
  rw [hs,hc]

theorem positiveBridge {n : ℕ} (f : Finset (Fin n) → ℝ) :
    Audit.A4346.plusPrinted f = Audit.A4346s18.positiveInfluence f := by
  unfold Audit.A4346.plusPrinted Audit.A4346.displayedPlus Audit.A4346.posInf Audit.A4346s18.positiveInfluence
  apply Finset.sum_congr rfl
  intro i _
  rw [edgeBridge] <;> rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4346.claim_18 ↔ Audit.A4346s18.claim_1 := by
  unfold Audit.A4346.claim_18 Audit.A4346s18.claim_1
  constructor
  · intro h n hn f hf hroot
    rw [← positiveBridge]
    exact h n hn f (fun A => (hf A).symm) ((rootBridge f).mpr hroot)
  · intro h n hn f hf hroot
    rw [positiveBridge]
    exact h n hn f (fun A => (hf A).symm) ((rootBridge f).mp hroot)

end Sub.S4346s18
