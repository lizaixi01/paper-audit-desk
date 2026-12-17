import Mathlib
import Audit.A4298
import Audit.A4298s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4298s6

set_option maxHeartbeats 100000 in
theorem solution : Audit.A4298.claim_6 ↔ Audit.A4298s6.claim_1 := by
  constructor
  · intro h m n A α hm hmn hnonneg htop htopex
    have h1 := h m n hm hmn A α hnonneg ⟨htop, htopex⟩
    have htr : Audit.A4298.trSq A = Audit.A4298s6.trAA A := rfl
    have hmass : Audit.A4298.mass A = Audit.A4298s6.normOne A := by
      unfold Audit.A4298.mass Audit.A4298s6.normOne
      exact Finset.sum_comm
    obtain ⟨h2, h3, h4, h5⟩ := h1
    refine ⟨?_, h3, h4, ?_⟩
    · rw [← htr]; exact h2
    · rw [← hmass]; exact h5
  · intro h m n hm hmn A a hnonneg htop
    have h1 := h m n A a hm hmn hnonneg htop.1 htop.2
    have htr : Audit.A4298.trSq A = Audit.A4298s6.trAA A := rfl
    have hmass : Audit.A4298.mass A = Audit.A4298s6.normOne A := by
      unfold Audit.A4298.mass Audit.A4298s6.normOne
      exact Finset.sum_comm
    obtain ⟨h2, h3, h4, h5⟩ := h1
    refine ⟨?_, h3, h4, ?_⟩
    · rw [htr]; exact h2
    · rw [hmass]; exact h5

end Sub.S4298s6
