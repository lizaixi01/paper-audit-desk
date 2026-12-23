import Mathlib
import Audit.A8942

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9618

theorem refute_claim_2 : ¬ Audit.A8942.claim_2 := by
  intro h
  obtain ⟨m, a, α, β, _hm, happrox, hlip, _hα⟩ :=
    h 1 1 1 one_pos one_pos one_pos (fun x => if x = 0 then 100 else 0)
      ⟨0, by
        intro x hx
        rw [if_neg]
        intro hx0
        rw [hx0] at hx
        norm_num at hx⟩
  have h0 := happrox 0
  have h2 := happrox 2
  have hl := hlip 0 2
  simp only [] at h0 h2
  norm_num at h2 hl
  simp only [zero_sub, if_true] at h0 h2 hl
  obtain ⟨h0l, h0r⟩ := abs_le.mp h0
  obtain ⟨h2l, h2r⟩ := abs_le.mp h2
  obtain ⟨hll, hlr⟩ := abs_le.mp hl
  linarith

end Sub.S9618
