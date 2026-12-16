import Mathlib
import Audit.A4346
import Audit.A4346s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4469

open Finset Audit.A4346 Audit.A4346s19

lemma rooted_eq {n : ℕ} {F : Finset (Finset (Fin n))} {A : Finset (Fin n)} {i : Fin n} :
    Audit.A4346.RootedIn F A i ↔ paRooted F A i := by
  unfold Audit.A4346.RootedIn Audit.A4346s19.paRooted
  constructor
  · rintro ⟨hi, h⟩; exact ⟨hi, fun B hiB hBA => h B hBA hiB⟩
  · rintro ⟨hi, h⟩; exact ⟨hi, fun B hBA hiB => h B hiB hBA⟩

theorem solution : Audit.A4346.claim_19 ↔ Audit.A4346s19.claim_1 := by
  constructor
  · intro h n hn F hF hc
    have hFo : Audit.A4346.SimplyRooted F := by
      intro A hA; obtain ⟨i, hi⟩ := hF A hA; exact ⟨i, rooted_eq.mpr hi⟩
    obtain ⟨i, hi⟩ := h n hn F hFo hc
    exact ⟨i, by simpa [Audit.A4346.freq, paDegree] using hi⟩
  · intro h n hn F hF hc
    have hFp : paSimplyRooted F := by
      intro A hA; obtain ⟨i, hi⟩ := hF A hA; exact ⟨i, rooted_eq.mp hi⟩
    obtain ⟨i, hi⟩ := h n hn F hFp hc
    exact ⟨i, by simpa [Audit.A4346.freq, paDegree] using hi⟩

end Sub.S4469
