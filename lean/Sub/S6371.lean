import Mathlib
import Audit.A4171
import Audit.A4171s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6371

lemma nullLaw_iff_isNullnormWithZero {L : Type} [Lattice L] [BoundedOrder L]
    (V : L → L → L) (a : L) :
    Audit.A4171.NullLaw a V ↔ Audit.A4171s1.isNullnormWithZero V a := by
  constructor
  · intro h
    refine ⟨h.comm, h.assoc, h.mono, ?_, h.bot, h.top⟩
    intro x y₁ y₂ hy
    rw [h.comm x y₁, h.comm x y₂]
    exact h.mono y₁ y₂ x hy
  · rintro ⟨hcomm, hassoc, hmono1, _, hbot, htop⟩
    exact ⟨hcomm, hassoc, hmono1, hbot, htop⟩

theorem solution : Audit.A4171.claim_1 ↔ Audit.A4171s1.claim_1 := by
  constructor
  · intro h L _ _ V a hV x
    exact h L a V ((nullLaw_iff_isNullnormWithZero V a).mpr hV) x
  · intro h L _ _ a V hV x
    exact h L V a ((nullLaw_iff_isNullnormWithZero V a).mp hV) x

end Sub.S6371
