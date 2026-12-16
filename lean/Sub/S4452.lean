import Mathlib
import Audit.A4346
import Audit.A4346s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4452

open Finset Audit.A4346 Audit.A4346s9

lemma rooted_eq {n : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin n)} {i : Fin n} :
    Audit.A4346.RootedIn F A i ↔ paRooted F A i := by
  unfold Audit.A4346.RootedIn Audit.A4346s9.paRooted
  constructor
  · rintro ⟨hi, h⟩; exact ⟨hi, fun B hiB hBA => h B hBA hiB⟩
  · rintro ⟨hi, h⟩; exact ⟨hi, fun B hBA hiB => h B hiB hBA⟩

theorem solution : Audit.A4346.claim_9 ↔ Audit.A4346s9.claim_1 := by
  constructor
  · intro h n F A hF hA
    have hn : 1 ≤ n := by
      obtain ⟨i, hi⟩ := hF A hA
      have := i.isLt; omega
    have hFo : Audit.A4346.SimplyRooted F := by
      intro A hA; obtain ⟨i, hi⟩ := hF A hA; exact ⟨i, rooted_eq.mpr hi⟩
    have ho := h n hn F hFo A hA
    constructor
    · rintro ⟨i, hi, hu⟩
      refine ⟨i, hi, hu, ho.1 i (rooted_eq.mpr hi) (fun j hj => hu j (rooted_eq.mp hj))⟩
    · intro hno
      apply ho.2
      rintro ⟨i, hi, hu⟩
      exact hno ⟨i, rooted_eq.mp hi, fun j hj => hu j (rooted_eq.mpr hj)⟩
  · intro h n hn F hF A hA
    have hFs : paSimplyRooted F := by
      intro A hA; obtain ⟨i, hi⟩ := hF A hA; exact ⟨i, rooted_eq.mp hi⟩
    have hs := h n F A hFs hA
    constructor
    · intro i hi hu
      have hpi : Audit.A4346s9.paRooted F A i := rooted_eq.mp hi
      have hpu : ∀ j, Audit.A4346s9.paRooted F A j → j = i := fun j hj => hu j (rooted_eq.mpr hj)
      obtain ⟨k, hk, hku, heq⟩ := hs.1 ⟨i, hpi, hpu⟩
      have hki : k = i := hu k (rooted_eq.mpr hk)
      rw [hki] at heq
      exact heq
    · intro hno
      apply hs.2
      rintro ⟨i, hi, hu⟩
      exact hno ⟨i, rooted_eq.mpr hi, fun j hj => hu j (rooted_eq.mp hj)⟩

end Sub.S4452
