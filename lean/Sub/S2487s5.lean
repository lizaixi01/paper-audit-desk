import Mathlib
import Audit.A2487
import Audit.A2487s5

set_option autoImplicit false

namespace Sub.S2487s5

theorem solution : Audit.A2487.claim_5 ↔ Audit.A2487s5.claim_1 := by
  have hIcc0 : Finset.Icc 1 0 = ∅ := by
    ext x
    simp only [Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exfalso
      omega
    · intro h
      simp at h
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  have ha : Audit.A2487s5.sumA 1 = 1 := by
    norm_num [Audit.A2487s5.sumA, hIcc0, Finset.sum_range_succ, Nat.choose]
  have hb : Audit.A2487s5.sumB 1 = -(3 / 2 : ℝ) := by
    norm_num [Audit.A2487s5.sumB, hIcc2, Finset.sum_insert, Finset.sum_singleton, Finset.sum_range_succ, Nat.choose]
  have hnot : ¬ Audit.A2487s5.claim_1 := by
    intro h
    have h' := (h 1 le_rfl).1.symm.trans (h 1 le_rfl).2.1
    norm_num [ha, hb] at h'
  constructor
  · intro h
    exact absurd h Audit.A2487.refute_claim_5
  · intro h
    exact absurd h hnot

end Sub.S2487s5
