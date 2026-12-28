import Mathlib
import Audit.A3636
import Audit.A3636s69

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s69

theorem solution : Audit.A3636.claim_69 ↔ Audit.A3636s69.claim_1 := by
  let f := fun i : Fin 2 => 2 * Audit.A3636.sgPathCos i
  have h0 : f 0 = Audit.A3636s69.signedPathEigenvalue 2 1 := by
    norm_num [f, Audit.A3636.sgPathCos, Audit.A3636.sgI, Audit.A3636s69.signedPathEigenvalue]
  have h1 : f 1 = Audit.A3636s69.signedPathEigenvalue 2 2 := by
    norm_num [f, Audit.A3636.sgPathCos, Audit.A3636.sgI, Audit.A3636s69.signedPathEigenvalue]
  have hu : (Finset.univ : Finset (Fin 2)).val = (0 : Fin 2) ::ₘ 1 ::ₘ 0 := by decide
  unfold Audit.A3636.claim_69 Audit.A3636.sgValues Audit.A3636s69.claim_1
  rw [hu, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero, ← h0, ← h1]
  change ((f 0 ::ₘ f 1 ::ₘ 0 : Multiset ℝ) = 1 ::ₘ (-1) ::ₘ 0) ↔ _
  constructor
  · intro h
    have hm : f 0 ∈ (1 ::ₘ (-1) ::ₘ 0 : Multiset ℝ) := h ▸ Multiset.mem_cons_self _ _
    have hpos : 0 < f 0 := by
      rw [h0]
      unfold Audit.A3636s69.signedPathEigenvalue
      apply mul_pos (by norm_num)
      apply Real.cos_pos_of_mem_Ioo
      norm_num
      constructor <;> linarith [Real.pi_pos]
    have hfirst : f 0 = 1 := by
      simp at hm
      exact hm.resolve_right (by linarith)
    rw [hfirst] at h
    exact ⟨hfirst, (Multiset.cons_inj_left _).mp ((Multiset.cons_inj_right _).mp h)⟩
  · rintro ⟨ha,hb⟩
    rw [ha,hb]

end Sub.S3636s69
