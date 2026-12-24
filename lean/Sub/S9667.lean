import Mathlib
import Audit.A9044

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9667

theorem refute_claim_4 : ¬ Audit.A9044.claim_4 := by
  intro h
  have hAB : Audit.A9044.IsCCC
      (fun a b : Fin 1 => (0 : ℕ → ZMod 2)) 1 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      unfold Audit.A9044.corrSet Audit.A9044.corr Audit.A9044.corrPos
      simp
    · intro i τ hτ hlt
      exact absurd (by omega : τ = 0) hτ
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  have hcon := h 2 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ => 0) (fun _ _ _ => 0) hAB hAB
  have hauto := hcon.2.1 0 1 (by norm_num) (by norm_num)
  unfold Audit.A9044.corrSet Audit.A9044.corr Audit.A9044.corrPos
    Audit.A9044.mosccSeq Audit.A9044.concatSeq at hauto
  simp [Fin.sum_univ_two] at hauto

end Sub.S9667
