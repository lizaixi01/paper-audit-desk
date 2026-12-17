import Mathlib
import Audit.A3858
import Audit.A3858s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3858s25

open Finset
open scoped Classical

private theorem labels_agree {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    Audit.A3858s25.labels S = Audit.A3858s25.labels T ↔ S.image Fin.val = T.image Fin.val := by
  have hS : Audit.A3858s25.labels S = ↑(S.image Fin.val) := by
    ext i
    exact Finset.mem_image.symm
  have hT : Audit.A3858s25.labels T = ↑(T.image Fin.val) := by
    ext i
    exact Finset.mem_image.symm
  rw [hS,hT,Finset.coe_inj]

private theorem position_agrees {F : Type} [Field F] {k h : ℕ} (C : Fin h → Fin k → F) :
    Audit.A3858.displayedPosition C ↔ Audit.A3858s25.printedPosition C := by
  constructor
  · intro old I J e he
    obtain ⟨R,T,hR,hT,hb⟩ := old I J ⟨e,he⟩
    exact ⟨R,T,(labels_agree R I).mpr hR,(labels_agree T J).mpr hT,hb⟩
  · intro new I J ⟨e,he⟩
    obtain ⟨R,T,hR,hT,hb⟩ := new I J e he
    exact ⟨R,T,(labels_agree R I).mp hR,(labels_agree T J).mp hT,hb⟩

private theorem support_agrees {F : Type} [Field F] {h : ℕ} (μ : Fin h → F) (B : Finset (Fin h)) :
    Audit.A3858.nz μ = B ↔ ∀ j, j ∈ B ↔ μ j ≠ 0 := by
  unfold Audit.A3858.nz
  constructor
  · intro h j
    rw [← h, Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
  · intro h
    ext j
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ j)]
    exact (h j).symm

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3858.claim_25 ↔ Audit.A3858s25.claim_1 := by
  unfold Audit.A3858.claim_25 Audit.A3858s25.claim_1
  constructor
  · intro first k h F _ _ C hC B μ I hs he A hA
    exact first F k h C ((position_agrees C).mpr hC) I B ⟨μ,(support_agrees μ B).mpr hs,he⟩ A hA
  · intro second F _ _ k h C hC I B hE A hA
    obtain ⟨μ,hμ,he⟩ := hE
    exact second k h F C ((position_agrees C).mp hC) B μ I ((support_agrees μ B).mp hμ) he A hA

end Sub.S3858s25
