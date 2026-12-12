import Mathlib
import Audit.A2424

set_option autoImplicit false

namespace Sub.S2424h2

open scoped Topology BigOperators

set_option maxHeartbeats 800000 in
theorem solution : ¬ Audit.A2424.claim_2 := by
  intro hclaim
  have hsqrt25 : Real.sqrt (1 + 8 * (3 : ℝ)) = 5 := by
    rw [show (1 + 8 * (3 : ℝ)) = (5 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hu3 : Audit.A2424.u 3 = 3 := by
    have hux : Audit.A2424.u 3 = (1 + Real.sqrt (1 + 8 * (3 : ℝ))) / 2 := rfl
    rw [hux, hsqrt25]
    norm_num
  have hinner : HasDerivAt (fun x : ℝ => 1 + 8 * x) 8 3 := by
    simpa using ((hasDerivAt_id (3 : ℝ)).const_mul (8 : ℝ)).const_add (1 : ℝ)
  have hsqrt_deriv : HasDerivAt (fun x : ℝ => Real.sqrt (1 + 8 * x)) (4 / 5) 3 := by
    have hcomp := (Real.hasDerivAt_sqrt (show (1 + 8 * (3 : ℝ)) ≠ 0 by norm_num)).comp (3 : ℝ) hinner
    refine hcomp.congr_deriv ?_
    rw [hsqrt25]
    norm_num
  have hU : HasDerivAt Audit.A2424.u (2 / 5) 3 := by
    have hraw := (hsqrt_deriv.const_add (1 : ℝ)).div_const (2 : ℝ)
    refine hraw.congr_deriv ?_
    norm_num
  have hpoly : HasDerivAt (fun x : ℝ => Audit.A2424.u x * (Audit.A2424.u x - 1) * (Audit.A2424.u x - 2) / 6) (11 / 15) 3 := by
    have hraw := ((hU.mul (hU.sub_const (1 : ℝ))).mul (hU.sub_const (2 : ℝ))).div_const (6 : ℝ)
    refine hraw.congr_deriv ?_
    norm_num [hu3]
  have hreal : ∀ y : ℝ, Audit.A2424.realChoose y 3 = y * (y - 1) * (y - 2) / 6 := by
    intro y
    norm_num [Audit.A2424.realChoose, Finset.prod_range_succ] <;> ring
  have hloc : ∀ x : ℝ, 1 < x → Audit.A2424.u x * (Audit.A2424.u x - 1) * (Audit.A2424.u x - 2) / 6 = Audit.A2424.f 4 x := by
    intro x hx
    have hlt9 : (9 : ℝ) < 1 + 8 * x := by linarith
    have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = (3 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hsqrt_gt : (3 : ℝ) < Real.sqrt (1 + 8 * x) := by
      rw [← hsqrt9]
      exact Real.sqrt_lt_sqrt (by norm_num) hlt9
    have hu_gt : 2 < Audit.A2424.u x := by
      have hux : Audit.A2424.u x = (1 + Real.sqrt (1 + 8 * x)) / 2 := rfl
      rw [hux]
      linarith
    have hnot : ¬ Audit.A2424.u x < ((4 : ℕ) : ℝ) - 2 := by
      intro hlt
      norm_num at hlt
      linarith
    have hf : Audit.A2424.f 4 x = if Audit.A2424.u x < ((4 : ℕ) : ℝ) - 2 then 0 else Audit.A2424.realChoose (Audit.A2424.u x) (4 - 1) := rfl
    rw [hf, if_neg hnot]
    exact (hreal (Audit.A2424.u x)).symm
  have hev : (fun x : ℝ => Audit.A2424.u x * (Audit.A2424.u x - 1) * (Audit.A2424.u x - 2) / 6) =ᶠ[𝓝 (3 : ℝ)] Audit.A2424.f 4 := by
    filter_upwards [eventually_gt_nhds (show (1 : ℝ) < 3 by norm_num)] with x hx
    exact hloc x hx
  have hderiv_eq : deriv (Audit.A2424.f 4) 3 = 11 / 15 := by
    rw [← hev.deriv_eq]
    exact hpoly.deriv
  have e0 : (Finset.range (4 - 1)).erase (0 : ℕ) = {1, 2} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have e1 : (Finset.range (4 - 1)).erase (1 : ℕ) = {0, 2} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have e2 : (Finset.range (4 - 1)).erase (2 : ℕ) = {0, 1} := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  have hsum : (∑ j ∈ Finset.range (4 - 1), ∏ i ∈ (Finset.range (4 - 1)).erase j, (Audit.A2424.u 3 - (i : ℝ))) = 11 := by
    norm_num [Finset.sum_range_succ, hu3, e0, e1, e2, Finset.prod_pair] <;> ring
  have hprint : Audit.A2424.printedDerivative 4 3 = 22 / 5 := by
    have hpd : Audit.A2424.printedDerivative 4 3 = (2 / Real.sqrt (1 + 8 * (3 : ℝ))) * ∑ j ∈ Finset.range (4 - 1), ∏ i ∈ (Finset.range (4 - 1)).erase j, (Audit.A2424.u 3 - (i : ℝ)) := rfl
    rw [hpd, hsqrt25, hsum]
    norm_num
  have hcond : Audit.A2424.realChoose (((4 : ℕ) : ℝ) - 2) 2 < (3 : ℝ) := by
    norm_num [Audit.A2424.realChoose, Finset.prod_range_succ]
  have hcontra := hclaim 4 3 (by norm_num) hcond
  rw [hderiv_eq, hprint] at hcontra
  norm_num at hcontra

end Sub.S2424h2
