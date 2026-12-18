import Mathlib
import Audit.A5121
import Audit.A5121s24

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5121s24

open Finset
open scoped Classical

private theorem labels_agree {m n : ℕ} (S : Finset (Fin m)) (T : Finset (Fin n)) :
    Audit.A5121s24.labels S = Audit.A5121s24.labels T ↔ S.image Fin.val = T.image Fin.val := by
  have hS : Audit.A5121s24.labels S = ↑(S.image Fin.val) := by
    ext i
    exact Finset.mem_image.symm
  have hT : Audit.A5121s24.labels T = ↑(T.image Fin.val) := by
    ext i
    exact Finset.mem_image.symm
  rw [hS,hT,Finset.coe_inj]

private theorem position_agrees {F : Type} [Field F] {k h : ℕ} (C : Fin h → Fin k → F) :
    Audit.A5121.displayedPosition C ↔ Audit.A5121s24.printedPosition C := by
  constructor
  · intro old I J e he
    obtain ⟨R,T,hR,hT,hb⟩ := old I J ⟨e,he⟩
    exact ⟨R,T,(labels_agree R I).mpr hR,(labels_agree T J).mpr hT,hb⟩
  · intro new I J ⟨e,he⟩
    obtain ⟨R,T,hR,hT,hb⟩ := new I J e he
    exact ⟨R,T,(labels_agree R I).mp hR,(labels_agree T J).mp hT,hb⟩

private theorem recovery_agrees {F : Type} [Field F] {k h : ℕ} (C : Fin h → Fin k → F) :
    Audit.A5121.pyramid C ↔ Audit.A5121s24.decodesHallPatterns C := by
  constructor
  · intro old I J hm x y he
    exact old I J hm x y (fun i hi => congrFun (congrArg Prod.fst he) ⟨i,hi⟩)
      (fun j hj => congrFun (congrArg Prod.snd he) ⟨j,hj⟩)
  · intro new I J hm x y hu hp
    apply new I J hm
    exact Prod.ext (funext fun i => hu i.val i.property) (funext fun j => hp j.val j.property)

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5121.claim_24 ↔ Audit.A5121s24.claim_1 := by
  unfold Audit.A5121.claim_24 Audit.A5121s24.claim_1
  constructor
  · intro first k h F _ _ C
    exact (position_agrees C).symm.trans ((first F k h C).symm.trans (recovery_agrees C))
  · intro second F _ _ k h C
    exact (recovery_agrees C).trans ((second k h F C).symm.trans (position_agrees C).symm)

end Sub.S5121s24
