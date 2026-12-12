import Mathlib
import Audit.A2424
import Audit.A2424s2

set_option autoImplicit false

namespace Sub.S2424s2

theorem solution : Audit.A2424.claim_2 ↔ Audit.A2424s2.claim_1 := by
  have hchoose : ∀ (y : ℝ) (k : ℕ), Audit.A2424.realChoose y k = Audit.A2424s2.genBinom y k := fun y k => rfl
  have hu_eq : ∀ x : ℝ, Audit.A2424.u x = Audit.A2424s2.uOf x := fun x => rfl
  have hf_eq : ∀ t : ℕ, Audit.A2424.f t = Audit.A2424s2.fOf t := fun t => rfl
  have hpos_of : ∀ (t : ℕ) (x : ℝ), 4 ≤ t → Audit.A2424s2.genBinom ((t : ℝ) - 2) 2 < x → (0 : ℝ) < 1 + 8 * x := by
    intro t x ht hx
    have htR : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have h2 : Audit.A2424s2.genBinom ((t : ℝ) - 2) 2 = ((t : ℝ) - 2) * (((t : ℝ) - 2) - 1) / 2 := by
      simp [Audit.A2424s2.genBinom, Audit.A2424s2.descProd, Finset.prod_range_succ] <;> ring
    rw [h2] at hx
    have hnn : (0 : ℝ) ≤ ((t : ℝ) - 2) * (((t : ℝ) - 2) - 1) / 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
    linarith
  have hderiv_of : ∀ x : ℝ, (0 : ℝ) < 1 + 8 * x → deriv Audit.A2424s2.uOf x = 2 / Real.sqrt (1 + 8 * x) := by
    intro x hpos
    have hspos : (0 : ℝ) < Real.sqrt (1 + 8 * x) := Real.sqrt_pos.mpr hpos
    have hsne : Real.sqrt (1 + 8 * x) ≠ 0 := ne_of_gt hspos
    have hid : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hmul : HasDerivAt (fun y : ℝ => 8 * y) 8 x := by
      simpa using hid.const_mul 8
    have haff : HasDerivAt (fun y : ℝ => 1 + 8 * y) 8 x := by
      simpa using hmul.const_add 1
    have hsqrt : HasDerivAt (fun y : ℝ => Real.sqrt (1 + 8 * y)) (8 / (2 * Real.sqrt (1 + 8 * x))) x :=
      haff.sqrt (ne_of_gt hpos)
    have hnum : HasDerivAt (fun y : ℝ => 1 + Real.sqrt (1 + 8 * y)) (8 / (2 * Real.sqrt (1 + 8 * x))) x := by
      simpa using hsqrt.const_add 1
    have hdiv : HasDerivAt (fun y : ℝ => (1 + Real.sqrt (1 + 8 * y)) / 2) ((8 / (2 * Real.sqrt (1 + 8 * x))) / 2) x :=
      hnum.div_const 2
    have heq : (8 / (2 * Real.sqrt (1 + 8 * x))) / 2 = 2 / Real.sqrt (1 + 8 * x) := by
      field_simp [hsne] <;> ring
    rw [heq] at hdiv
    have hfinal : HasDerivAt Audit.A2424s2.uOf (2 / Real.sqrt (1 + 8 * x)) x := hdiv
    exact hfinal.deriv
  constructor
  · intro h t x ht hx
    have hx' : Audit.A2424.realChoose ((t : ℝ) - 2) 2 < x := by
      rw [hchoose]
      exact hx
    have hmain := h t x ht hx'
    have hpos : (0 : ℝ) < 1 + 8 * x := hpos_of t x ht hx
    have hder := hderiv_of x hpos
    rw [← hf_eq t, hmain]
    unfold Audit.A2424.printedDerivative Audit.A2424s2.derivBracket
    rw [hu_eq x, hder]
  · intro h t x ht hx
    have hx' : Audit.A2424s2.genBinom ((t : ℝ) - 2) 2 < x := by
      rw [← hchoose]
      exact hx
    have hmain := h t x ht hx'
    have hpos : (0 : ℝ) < 1 + 8 * x := hpos_of t x ht hx'
    have hder := hderiv_of x hpos
    rw [hf_eq t, hmain]
    unfold Audit.A2424.printedDerivative Audit.A2424s2.derivBracket
    rw [hu_eq x, hder]

end Sub.S2424s2
