import Audit.A3081
import Audit.A3081s37

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3081s37

open Finset

theorem family_readback (n r z : ℕ) (X : Finset ℕ) :
    Audit.A3081.hilton n r z X = Audit.A3081s37.familyH n r z X := by
  unfold Audit.A3081.hilton Audit.A3081.fullStar Audit.A3081.layer
    Audit.A3081.initialN Audit.A3081s37.familyH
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
theorem solution : Audit.A3081.claim_37 ↔ Audit.A3081s37.claim_1 := by
  unfold Audit.A3081.claim_37 Audit.A3081s37.claim_1 Audit.A3081.centerCase
    Audit.A3081.uniformFam Audit.A3081.meetsFam Audit.A3081.moveF
  constructor
  · intro h n r i j X F hr hn hj hi hij hX hjX hiX hF hmeet he hne
    rw [← family_readback n r j X] at he hne
    rw [← family_readback n r i (insert i (X.erase j))]
    exact h n r i j X F
      ⟨hr,hn,hj,hi,hij,hX,hjX,hiX,hF,
        fun {A} ha {B} hb => not_disjoint_iff_nonempty_inter.mpr (hmeet A ha B hb),he,hne⟩
  · rintro h n r i j X F ⟨hr,hn,hj,hi,hij,hX,hjX,hiX,hF,hmeet,he,hne⟩
    rw [family_readback n r j X] at he hne
    rw [family_readback n r i (insert i (X.erase j))]
    exact h n r i j X F hr hn hj hi hij hX hjX hiX hF
      (fun A ha B hb => not_disjoint_iff_nonempty_inter.mp (hmeet ha hb)) he hne

end Sub.S3081s37
