import Mathlib
import Audit.A9114

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9682

theorem refute_claim_1 : ¬ Audit.A9114.claim_1 := by
  intro h
  have hiff := h 3 3 2 (ZMod 3) ⟨3, 1, by norm_num, by decide, by norm_num, by norm_num⟩
    (by decide) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => 1) 0
  have hleft : Function.Injective (fun _ : Fin 2 => (1 : ZMod 3)) →
      (∀ i : Fin 2, (fun _ : Fin 2 => (1 : ZMod 3)) i ≠ 0) →
      (∀ i : Fin 3, (fun _ : Fin 3 => (1 : ZMod 3)) i ≠ 0) →
      Audit.A9114.isNMDSOne (Audit.A9114.mgrsGenOne 2 3 (fun _ : Fin 2 => (1 : ZMod 3)) (fun _ : Fin 3 => (1 : ZMod 3)) 0) := by
    intro hinj _ _
    have h01 : (0 : Fin 2) = 1 := hinj rfl
    exact absurd h01 (by decide)
  have hright := hiff.mp hleft
  obtain ⟨S, hcard, hsum⟩ := hright
  simp [hcard] at hsum

end Sub.S9682
