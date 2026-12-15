import Mathlib
import Audit.A2892
import Audit.A2892s85

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2892s85

theorem solution : Audit.A2892.claim_85 ↔ Audit.A2892s85.claim_1 := by
  constructor
  · intro hL
    have hfalse : False := by
      have hq : Audit.A2892.mxQhyp 2 1 := by
        refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
        show IsCoprime ((2 : ℤ) / 1 - 1) 1
        exact isCoprime_one_right
      have h2 := hL 2 1 (-39) hq (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨_, hb⟩ := h2
      have hform : Audit.A2892.mxIsForm 2 1 (-39) ⟨2, 1, 5, 0, 0⟩ := by
        refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
        norm_num [Audit.A2892.mxDisc]
      obtain ⟨A, _, _, α, β, γ, _, _, _, hRange, _, _⟩ := hb _ hform
      obtain ⟨_, _, hb_lt, _⟩ := hRange
      norm_num at hb_lt
      have hs3 : (3 : ℝ) < Real.sqrt (39 / 3) := by
        have hlt : Real.sqrt (9 : ℝ) < Real.sqrt (39 / 3) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have h9 : Real.sqrt (9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        rwa [h9] at hlt
      linarith
    cases hfalse
  · intro hR
    have hfalse : False := by
      have h2 := hR 2 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) 2 (by norm_num)
      obtain ⟨α, β, γ, hdisc, _, _, hαpos, _, _, _, _, _, hγlt, _⟩ := h2.2
      have hdiscR : (β : ℝ) ^ 2 - 4 * (2 : ℝ) * (α : ℝ) * (γ : ℝ) = -39 := by
        exact_mod_cast hdisc
      have hden : (4 : ℝ) * ((2 : ℤ) : ℝ) * (α : ℝ) ≠ 0 := by
        apply mul_ne_zero _ (ne_of_gt hαpos)
        apply mul_ne_zero (by norm_num) (by norm_num)
      have heq : (γ : ℝ) =
          (|(((1 - 8 * 5 : ℤ) : ℝ))| + (β : ℝ) ^ 2) /
            (4 * ((2 : ℤ) : ℝ) * (α : ℝ)) := by
        field_simp
        norm_num at hdiscR ⊢
        linarith
      rw [heq] at hγlt
      exact lt_irrefl _ hγlt
    cases hfalse

end Sub.S2892s85
