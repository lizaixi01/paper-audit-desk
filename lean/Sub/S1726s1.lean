import Mathlib
import Audit.A1726
import Audit.A1726s1

set_option autoImplicit false

namespace Sub.S1726s1

open scoped BigOperators

theorem solution : Audit.A1726.claim_1 ↔ Audit.A1726s1.claim_1 := by
  have hlog : Real.log 2 ≠ 0 := by
    intro h
    have he := congrArg Real.exp h
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
    norm_num at he

  have hexp : Real.exp (Real.log 2) = 2 :=
    Real.exp_log (by norm_num)

  have hzero :
      iteratedDeriv 0 (fun u : ℝ => 1 / (1 - Real.exp (-u))) (Real.log 2) = 2 := by
    rw [iteratedDeriv_zero, Real.exp_neg, hexp]
    norm_num

  have hmatA : Audit.A1726.printedMatrix 1 1 = 1 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [Audit.A1726.printedMatrix]

  have hb : Audit.A1726.printedB 1 1 = 1 := by
    norm_num [Audit.A1726.printedB, Audit.A1726.printedA, hmatA, Matrix.det_one]

  have hmatB : Audit.A1726s1.Mmat 1 1 1 = 1 := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      norm_num [Audit.A1726s1.Mmat]

  have hc : Audit.A1726s1.bcoef 1 1 = 1 := by
    norm_num [Audit.A1726s1.bcoef, Audit.A1726s1.acoef,
      Audit.A1726s1.Mdet, hmatB, Matrix.det_one]

  have hfirst : ¬ Audit.A1726.claim_1 := by
    intro h
    have h' := h 1 (Real.log 2) (by norm_num) hlog
    have hs :
        (∑ j ∈ Finset.range 1,
          Audit.A1726.printedB 1 (j + 1) *
            iteratedDeriv j (fun u : ℝ => 1 / (1 - Real.exp (-u))) (Real.log 2)) =
        Audit.A1726.printedB 1 1 *
          iteratedDeriv 0 (fun u : ℝ => 1 / (1 - Real.exp (-u))) (Real.log 2) := by
      simp
    rw [hs, hb, hzero] at h'
    norm_num [hexp] at h'

  have hsecond : ¬ Audit.A1726s1.claim_1 := by
    intro h
    have h' := h 1 1 (Real.log 2) (by norm_num) (by norm_num) hlog
    have hs :
        (∑ i' ∈ Finset.Icc 1 1,
          (Audit.A1726s1.bcoef 1 i' : ℝ) *
            iteratedDeriv (i' - 1)
              (fun x : ℝ => 1 / (1 - Real.exp (-x))) (Real.log 2)) =
        (Audit.A1726s1.bcoef 1 1 : ℝ) *
          iteratedDeriv 0 (fun x : ℝ => 1 / (1 - Real.exp (-x))) (Real.log 2) := by
      simp
    rw [hs, hc, hzero] at h'
    norm_num [hexp] at h'

  exact ⟨fun h => (hfirst h).elim, fun h => (hsecond h).elim⟩

end Sub.S1726s1
