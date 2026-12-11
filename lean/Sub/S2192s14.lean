import Mathlib
import Audit.A2192
import Audit.A2192s14

set_option autoImplicit false

namespace Sub.S2192s14

theorem solution : Audit.A2192.claim_14 ↔ Audit.A2192s14.claim_1 := by
  have h1 : ¬ Audit.A2192.claim_14 := Audit.A2192.refute_claim_14
  have h2 : ¬ Audit.A2192s14.claim_1 := by
    intro h
    have hdeg : ∀ i : Fin 2,
        (Finset.univ.filter (fun j : Fin 2 => i.val + 1 = j.val ∨ j.val + 1 = i.val)).card = 1 := by
      intro i
      fin_cases i <;> decide
    have hmat : Audit.A2192s14.AalphaMat (1 : ℝ) 2 = 1 := by
      have ha : Audit.A2192s14.AalphaMat (1 : ℝ) 2 = Audit.A2192s14.pathDegMat 2 := by
        simp [Audit.A2192s14.AalphaMat]
      rw [ha]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Audit.A2192s14.pathDegMat, hdeg i]
      · simp [Audit.A2192s14.pathDegMat, hij]
    have hspec : Audit.A2192s14.spectralRadius (Audit.A2192s14.AalphaMat (1 : ℝ) 2) = 1 := by
      rw [hmat]
      unfold Audit.A2192s14.spectralRadius
      have he : {r : ℝ | ∃ μ : ℝ, ∃ x : Fin 2 → ℝ, x ≠ 0 ∧
          Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) x = μ • x ∧ r = |μ|} = {1} := by
        ext r
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨μ, x, hx0, hx, hr⟩
          have hx1 : Matrix.mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ) x = x := by simp
          rw [hx1] at hx
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
          simp at hi
          have hxi : x i = μ * x i := by
            have hxi' := congrFun hx i
            simpa using hxi'
          have hμ : μ = 1 := by
            have h2 : μ * x i = 1 * x i := by
              rw [one_mul]
              exact hxi.symm
            exact mul_right_cancel₀ hi h2
          rw [hr, hμ]
          simp
        · intro hr
          refine ⟨1, fun _ => 1, ?_, ?_, ?_⟩
          · intro hzero
            have hz := congrFun hzero 0
            simp at hz
          · simp
          · simp [hr]
      rw [he, csSup_singleton]
    obtain ⟨_, hsecond⟩ := h 2 1 (by norm_num) (by norm_num)
    obtain ⟨_, hiff⟩ := hsecond ⟨by norm_num, by norm_num⟩
    have heq := hiff.mpr (Or.inr (Or.inr rfl))
    rw [hspec] at heq
    norm_num at heq
  exact iff_of_false h1 h2

end Sub.S2192s14
