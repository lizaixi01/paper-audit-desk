import Audit.A10905
import Audit.A10905s13
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S11109

open Audit.A10905 Audit.A10905s13

theorem solution : Audit.A10905.claim_13 ↔ Audit.A10905s13.claim_1 := by
  constructor
  · rintro ⟨C,n,hC,h⟩
    refine ⟨C * 2^n,n,by positivity,fun d hd U hu => ?_⟩
    have hd' : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    have hb : C * (1 + (d:ℝ)) ^ n ≤ C * 2 ^ n * (d:ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]
      gcongr
      linarith
    have H := h d U hu
    exact ⟨H.1.trans hb, fun p hp ht =>
      ⟨(H.2 p hp ht).1.trans hb, (H.2 p hp ht).2⟩⟩
  · rintro ⟨C,n,hC,h⟩
    refine ⟨C,n,hC,fun d U hu => ?_⟩
    by_cases hd : 0 < d
    · have hb : C * (d:ℝ) ^ n ≤ C * (1 + (d:ℝ)) ^ n := by
        gcongr
        linarith
      have H := h d hd U hu
      exact ⟨H.1.trans hb, fun p hp ht =>
        ⟨(H.2 p hp ht).1.trans hb, (H.2 p hp ht).2⟩⟩
    · have : d = 0 := Nat.eq_zero_of_not_pos hd
      subst d
      have he : @rowLoss 0 = fun _ => 0 := by
        funext V
        simp [rowLoss]
      rw [he]
      refine ⟨?_, fun p hp _ => ⟨?_, fun i => Fin.elim0 i⟩⟩
      · rw [abs_zero]; positivity
      · rw [iteratedFDeriv_const_of_ne (by omega : p ≠ 0), Pi.zero_apply, norm_zero]
        positivity

end Sub.S11109
