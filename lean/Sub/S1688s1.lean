import Mathlib
import Audit.A1688
import Audit.A1688s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1688s1

private def printed (k : Fin 8) : ℕ × ℕ :=
  ![(0,1), (1,2), (3,4), (7,8), (15,16), (33,32), (33,64), (81,64)] k

private theorem table_indices :
    Audit.A1688.firstTableRow =
      List.ofFn (fun k : Fin 8 => (k.val, (printed k).1, (printed k).2)) := by
  decide

private theorem table_values :
    ([0, 1 / 2, 3 / 4, 7 / 8, 15 / 16, 33 / 32, 33 / 64, 81 / 64] : List ℚ) =
      List.ofFn (fun k : Fin 8 => ((printed k).1 : ℚ) / ((printed k).2 : ℚ)) := by
  decide

private theorem scale_agrees (k : Fin 8) :
    (Audit.A1688.eulerFirstScaled 0 k.val : ℚ) =
      Audit.A1688s1.firstNegativeEuler 0 k.val * (2 : ℚ) ^ k.val := by
  fin_cases k <;> decide

private theorem test_agrees (k : Fin 8) :
    (printed k).2 * Audit.A1688.eulerFirstScaled 0 k.val = (printed k).1 * 2 ^ k.val ↔
      Audit.A1688s1.firstNegativeEuler 0 k.val = ((printed k).1 : ℚ) / ((printed k).2 : ℚ) := by
  have hd : ((printed k).2 : ℚ) ≠ 0 := by fin_cases k <;> decide
  have hp : (2 : ℚ) ^ k.val ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [eq_div_iff hd]
  constructor
  · intro h
    have h' : ((printed k).2 : ℚ) * (Audit.A1688.eulerFirstScaled 0 k.val : ℚ) =
        ((printed k).1 : ℚ) * (2 : ℚ) ^ k.val := by exact_mod_cast h
    rw [scale_agrees] at h'
    apply mul_right_cancel₀ hp
    convert h' using 1
    ring
  · intro h
    have h' : ((printed k).2 : ℚ) * (Audit.A1688.eulerFirstScaled 0 k.val : ℚ) =
        ((printed k).1 : ℚ) * (2 : ℚ) ^ k.val := by
      rw [scale_agrees]
      calc
        _ = (Audit.A1688s1.firstNegativeEuler 0 k.val * ((printed k).2 : ℚ)) *
            (2 : ℚ) ^ k.val := by ring
        _ = _ := by rw [h]
    exact_mod_cast h'

theorem solution : Audit.A1688.claim_1 ↔ Audit.A1688s1.claim_1 := by
  unfold Audit.A1688.claim_1 Audit.A1688s1.claim_1
  rw [table_indices, table_values, List.ofFn_inj, funext_iff]
  simp only [List.all_eq_true, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    beq_iff_eq]
  exact forall_congr' test_agrees

end Sub.S1688s1
