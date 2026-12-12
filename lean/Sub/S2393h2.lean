import Mathlib
import Audit.A2393

set_option autoImplicit false

namespace Sub.S2393h2

theorem solution : ¬ Audit.A2393.claim_2 := by
  intro hclaim
  set z : Fin 2 → Fin 3 := fun _ => ⟨2, by omega⟩ with hz
  obtain ⟨x, hx⟩ := hclaim 2 (by omega) z
  have hb : ∀ j : Fin 2, (x j).val ≤ 1 := by
    intro j
    have hj := (x j).isLt
    omega
  have hgrad : ∀ i : Fin 2, Audit.A2393.pathGradient x i ≤ 1 := by
    intro i
    have hi := i.isLt
    by_cases h1 : 0 < i.val
    · by_cases h2 : i.val + 1 < 2
      · exfalso
        omega
      · unfold Audit.A2393.pathGradient
        rw [dif_pos h1, dif_neg h2]
        simpa using hb ⟨i.val - 1, by omega⟩
    · by_cases h2 : i.val + 1 < 2
      · unfold Audit.A2393.pathGradient
        rw [dif_neg h1, dif_pos h2]
        simpa using hb ⟨i.val + 1, by omega⟩
      · unfold Audit.A2393.pathGradient
        rw [dif_neg h1, dif_neg h2]
        omega
  have hval : ∀ i : Fin 2, (z i).val = 2 := by
    intro i
    simp [hz]
  have hnone : ∀ i : Fin 2, ¬ Audit.A2393.pathGradient x i = (z i).val := by
    intro i heq
    rw [hval i] at heq
    have hg := hgrad i
    omega
  have hempty : (Finset.univ.filter (fun i => Audit.A2393.pathGradient x i = (z i).val)) = ∅ := by
    ext i
    simp [hnone]
  rw [hempty] at hx
  simp at hx

end Sub.S2393h2
