import Audit.A3081
import Audit.A3081s40

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s40

open Finset

theorem class_readback (X : Finset ℕ) (z i : ℕ) :
    (Audit.A3081s40.classH X z i).val = Audit.A3081.scoreH z X i := by
  unfold Audit.A3081s40.classH Audit.A3081.scoreH Audit.A3081.scoreK
  by_cases h : i = z
  · rw [if_pos h,if_pos h]
    rfl
  · rw [if_neg h,if_neg h]
    by_cases hi : i ∈ X
    · rw [if_pos hi,if_pos hi]
      rfl
    · rw [if_neg hi,if_neg hi]
      rfl

theorem unequal_classes (X : Finset ℕ) (z i j : ℕ) :
    Audit.A3081.scoreH z X i ≠ Audit.A3081.scoreH z X j ↔
      Audit.A3081s40.classH X z i ≠ Audit.A3081s40.classH X z j := by
  constructor
  · intro h e
    exact h ((class_readback X z i).symm.trans
      ((congrArg Fin.val e).trans (class_readback X z j)))
  · intro h e
    apply h
    apply Fin.val_injective
    rw [class_readback X z i,class_readback X z j,e]


theorem family_readback (n r z : ℕ) (X : Finset ℕ) :
    Audit.A3081.hilton n r z X = Audit.A3081s40.familyH n r z X := by
  unfold Audit.A3081.hilton Audit.A3081.fullStar Audit.A3081.layer
    Audit.A3081.initialN Audit.A3081s40.familyH
  have he :
      ((((Icc 1 n).powersetCard r).filter (fun A => z ∈ A)).filter
        (fun A => ¬ Disjoint A X)) =
      ((((Icc 1 n).powersetCard r).filter (fun A => z ∈ A)).filter
        (fun A => (A ∩ X).Nonempty)) := by
    ext A
    constructor
    · intro h
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨ha,not_disjoint_iff_nonempty_inter.mp hb⟩
    · intro h
      obtain ⟨ha,hb⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨ha,not_disjoint_iff_nonempty_inter.mpr hb⟩
  rw [he]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3081.claim_40 ↔ Audit.A3081s40.claim_1 := by
  unfold Audit.A3081.claim_40 Audit.A3081s40.claim_1 Audit.A3081.moveF Audit.A3081.swapS
  constructor
  · intro h n r hr hn z hz X hX hzX i hi j hj hij hclass
    have he := h n r hr hn z hz X hX hzX i hi j hj hij ((unequal_classes X z i j).mpr hclass)
    rw [← family_readback n r z X,← family_readback n r (Equiv.swap i j z) (X.image (Equiv.swap i j))]
    exact he
  · intro h n r hr hn z hz X hX hzX i hi j hj hij hclass
    have he := h n r hr hn z hz X hX hzX i hi j hj hij ((unequal_classes X z i j).mp hclass)
    rw [family_readback n r z X, family_readback n r (Equiv.swap i j z) (X.image (Equiv.swap i j))]
    exact he

end Sub.S3081s40
