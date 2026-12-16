import Mathlib
import Audit.A3537
import Audit.A3537s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3537s2

theorem solution : Audit.A3537.claim_2 ↔ Audit.A3537s2.claim_1 := by
  constructor
  · intro hA
    have hgen : ∀ a : ZMod 2, a ≠ 0 → ∃ i : ℕ, a = (1 : ZMod 2) ^ i := by
      intro a ha
      have hdec : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
      exact ⟨0, by simp [hdec a ha]⟩
    obtain ⟨k, a, hk0, hk1, -⟩ :=
      hA (ZMod 2) (1 : ZMod 2) (by decide) hgen 1 (by norm_num)
        (1 : ZMod 2) (1 : ZMod 2) (by decide) (by decide) rfl
    omega
  · intro hB
    obtain ⟨hOmni, -⟩ := hB (ZMod 2) (1 : (ZMod 2)ˣ) 1
      (by rw [orderOf_one, ZMod.card 2]) (by norm_num)
    obtain ⟨-, hIsoIff⟩ := hOmni (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ)
    have hIso : Audit.A3537s2.nIsometric1 1 (1 : (ZMod 2)ˣ) (1 : (ZMod 2)ˣ) :=
      ⟨AlgEquiv.refl, fun x y => rfl⟩
    obtain ⟨k, hk0, hk1, -⟩ := hIsoIff.mp hIso
    omega

end Sub.S3537s2
