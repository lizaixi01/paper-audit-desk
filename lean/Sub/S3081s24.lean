import Audit.A3081
import Audit.A3081s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s24

open Finset

theorem class_readback (X : Finset ℕ) (i : ℕ) :
    (Audit.A3081s24.classK X i).val = Audit.A3081.scoreK X i := by
  unfold Audit.A3081s24.classK Audit.A3081.scoreK
  by_cases h : i ∈ X
  · rw [if_pos h,if_pos h]
    rfl
  · rw [if_neg h,if_neg h]
    rfl

theorem unequal_classes (X : Finset ℕ) (i j : ℕ) :
    Audit.A3081.scoreK X i ≠ Audit.A3081.scoreK X j ↔
      Audit.A3081s24.classK X i ≠ Audit.A3081s24.classK X j := by
  constructor
  · intro h e
    exact h ((class_readback X i).symm.trans
      ((congrArg Fin.val e).trans (class_readback X j)))
  · intro h e
    apply h
    apply Fin.val_injective
    rw [class_readback X i,class_readback X j,e]

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3081.claim_24 ↔ Audit.A3081s24.claim_1 := by
  unfold Audit.A3081.claim_24 Audit.A3081s24.claim_1
  constructor
  · intro h n hn X hX i hi j hj hij hclass
    exact h n hn X hX i hi j hj hij ((unequal_classes X i j).mpr hclass)
  · intro h n hn X hX i hi j hj hij hclass
    exact h n hn X hX i hi j hj hij ((unequal_classes X i j).mp hclass)

end Sub.S3081s24
