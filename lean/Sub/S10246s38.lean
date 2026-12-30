import Mathlib
import Audit.A10246
import Audit.A10246s38

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10246s38

open Audit.A10246 Audit.A10246s38

private def splitAt (r c : ℝ) : Prop :=
  (c < 0 → activeL r c = Set.Ico 0 (r / c) ∧ inactiveL r c = Set.Ici (r / c)) ∧
  (0 < c → activeL r c = Set.Ici (r / c) ∧ inactiveL r c = Set.Ico 0 (r / c))

private theorem fromBilinear (h : Audit.A10246.claim_38) (r c : ℝ) : splitAt r c := by
  let x := -c-1
  let d := x*x+1
  have hd : 0 < d := add_pos_of_nonneg_of_pos (mul_self_nonneg x) one_pos
  have hs : strictOK normalH (fun _ => 1) c d := by
    refine ⟨(fun _ => x),?_,?_⟩
    · change 1 * x + c < 0
      unfold x
      linarith
    · exact lt_add_of_pos_right _ one_pos
  have hv : 0 < normalH.b (fun _ => 1) (fun _ => 1) := by
    change (0 : ℝ) < 1 * 1
    norm_num
  have H : splitAt (r * 1) c := h 1 normalH (fun _ => r) (fun _ => 1) c d hd hs hv
  rw [mul_one] at H
  exact H

private theorem fromMatrix (h : Audit.A10246s38.claim_1) (r c : ℝ) : splitAt r c := by
  let x := -c-1
  let d := x*x+1
  let I : Matrix (Fin 1) (Fin 1) ℝ := 1
  let b : Fin 1 → ℝ := fun _ => 1
  let g : Fin 1 → ℝ := fun _ => r
  have hd : 0 < d := add_pos_of_nonneg_of_pos (mul_self_nonneg x) one_pos
  have hs : ∃ z : Fin 1 → ℝ, dotProduct b z + c < 0 ∧ dotProduct z (I.mulVec z) < d := by
    refine ⟨(fun _ => x),?_,?_⟩
    · simp only [b,dotProduct,Fin.sum_univ_one,one_mul,x]
      linarith
    · simp only [I,Matrix.one_mulVec,dotProduct,Fin.sum_univ_one]
      exact lt_add_of_pos_right _ one_pos
  have val : lqclp_r g b I = r := by simp [lqclp_r,g,b,I,dotProduct]
  have H : splitAt (lqclp_r g b I) c := h 1 g b c d hd I (by simp [I,Matrix.IsSymm])
    Matrix.PosDef.one hs
  rw [val] at H
  exact H

theorem solution : Audit.A10246.claim_38 ↔ Audit.A10246s38.claim_1 := by
  constructor
  · intro h n g b c d hd H hsym hpos hs
    exact fromBilinear h (lqclp_r g b H) c
  · intro h n H u v c d hd hs hv
    exact fromMatrix h (H.b u v) c

end Sub.S10246s38
