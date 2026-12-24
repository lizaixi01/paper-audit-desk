import Mathlib
import Audit.A3521

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9661

theorem refute_claim_2 : ¬ Audit.A3521.claim_2 := by
  intro h
  obtain ⟨c, hc0, hc2, hc⟩ := h 3 (by norm_num)
  have hfree : Audit.A3521.SunflowerFreeBool 3
      ({fun _ => false} : Finset (Fin 0 → Bool)) := by
    intro t ht hinj
    have h01 : t 0 = t 1 := by
      funext i
      exact absurd i.2 (by omega)
    exact absurd (hinj h01) (by norm_num)
  have h1 := hc 0 {fun _ => false} hfree
  simp at h1

end Sub.S9661
