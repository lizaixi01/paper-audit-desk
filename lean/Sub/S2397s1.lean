import Mathlib
import Audit.A2397
import Audit.A2397s1

set_option autoImplicit false

namespace Sub.S2397s1

theorem solution : Audit.A2397.claim_1 ↔ Audit.A2397s1.claim_1 := by
  have hA : ¬ Audit.A2397.claim_1 := Audit.A2397.refute_claim_1
  have hB : ¬ Audit.A2397s1.claim_1 := by
    intro h
    unfold Audit.A2397s1.claim_1 at h
    obtain ⟨_, _, _, h4, _, _, _, _, _, _, _⟩ := h
    have h1 : Audit.A2397s1.d1fun (⊤ : WithTop ℕ) (((0 : ℕ) : WithTop ℕ)) = 0 := by
      simp [Audit.A2397s1.d1fun, Audit.A2397s1.valW]
    have h2 : Audit.A2397s1.d1fun (((0 : ℕ) : WithTop ℕ)) (⊤ : WithTop ℕ) = 0 := by
      simp [Audit.A2397s1.d1fun, Audit.A2397s1.valW]
    have hEq : (⊤ : WithTop ℕ) = (((0 : ℕ) : WithTop ℕ)) := (h4 _ _).mpr ⟨h1, h2⟩
    simp at hEq
  exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩

end Sub.S2397s1
