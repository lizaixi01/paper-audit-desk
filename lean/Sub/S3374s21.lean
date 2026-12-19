import Mathlib
import Audit.A3374
import Audit.A3374s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3374s21

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3374.claim_21 ↔ Audit.A3374s21.claim_1 := by
  constructor
  · intro h
    have a := (h Unit (fun _ => Fin 2) (fun _ => Audit.A3374.sgK 2) (fun _ => 1)
        (fun _ => (Audit.A3374.sgKPos 2).1) (fun _ => Audit.A3374.sgTriReg)).2.2.2
        (fun _ i => if i = 0 then -1 else 1) (fun _ => Audit.A3374.sgK2Spec)
    have b := a.1 (fun _ => 0) (by norm_num)
    have hf : False := by norm_num at b
    cases hf
  · intro h
    have hc : (1 : ℤ) - 0 = (0 - 2) * 0 :=
      (h { n := 0, m := 1, k := 0, AverageDegreeSigma := 0, AverageDegreeLine := -2 }
        ⟨rfl, by norm_num⟩).2
    have hf : False := by norm_num at hc
    cases hf

end Sub.S3374s21
