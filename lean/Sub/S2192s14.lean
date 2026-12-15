import Mathlib
import Audit.A2192
import Audit.A2192s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2192s14

theorem solution : Audit.A2192.claim_14 ↔ Audit.A2192s14.claim_1 := by
  have hdeg : ∀ v : Fin 1, (SimpleGraph.pathGraph 1).degree v = 0 := by
    intro v
    have hneigh : (SimpleGraph.pathGraph 1).neighborFinset v = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro u hu
      rw [SimpleGraph.mem_neighborFinset] at hu
      have huv : u = v := Subsingleton.elim u v
      subst huv
      exact hu.ne rfl
    simp only [SimpleGraph.degree, hneigh, Finset.card_empty]
  have hM1 : Audit.A2192.matAα (SimpleGraph.pathGraph 1) 1 = 0 := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [Audit.A2192.matAα, Audit.A2192.matDeg, hdeg i]
  have hSR1 : Audit.A2192.spectralRadius (Audit.A2192.matAα (SimpleGraph.pathGraph 1) 1) = 0 := by
    rw [hM1]
    simp [Audit.A2192.spectralRadius]
  have hM2 : Audit.A2192s14.AalphaMat 1 1 = 0 := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    have hcard : (Finset.univ.filter (fun j : Fin 1 => i.val + 1 = j.val ∨ j.val + 1 = i.val)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hji : j.val = i.val := by
        have hEq : j = i := Subsingleton.elim j i
        rw [hEq]
      rcases hj with h | h <;> omega
    simp [Audit.A2192s14.AalphaMat, Audit.A2192s14.pathDegMat, Audit.A2192s14.pathAdjMat, hcard]
  have hSR2 : Audit.A2192s14.spectralRadius (Audit.A2192s14.AalphaMat 1 1) = 0 := by
    have hset : {r : ℝ | ∃ μ : ℝ, ∃ x : Fin 1 → ℝ, x ≠ 0 ∧ Matrix.mulVec (Audit.A2192s14.AalphaMat 1 1) x = μ • x ∧ r = |μ|} = {0} := by
      ext r
      constructor
      · rintro ⟨μ, x, hx, hEq, rfl⟩
        rw [hM2] at hEq
        have hμ : μ • x = 0 := by simpa using hEq.symm
        rcases smul_eq_zero.mp hμ with h | h
        · simp [h]
        · contradiction
      · intro hr
        have hr0 : r = 0 := by simpa using hr
        subst hr0
        refine ⟨0, fun _ => 1, ?_, ?_, rfl⟩
        · intro hcon
          have hval := congr_fun hcon 0
          simp at hval
        · rw [hM2]
          simp
    simp [Audit.A2192s14.spectralRadius, hset]
  constructor
  · intro h14
    have hfalse : False := by
      have htmp := h14 1 1 (le_refl 1) zero_le_one (le_refl 1)
      dsimp only at htmp
      rw [hSR1] at htmp
      have heq := htmp.2.mpr (Or.inr (Or.inr rfl))
      norm_num at heq
    cases hfalse
  · intro h31
    have hfalse : False := by
      have htmp := (h31 1 1 zero_le_one (le_refl 1)).2 ⟨by norm_num, le_refl 1⟩
      rw [hSR2] at htmp
      have heq := htmp.2.mpr (Or.inr (Or.inr rfl))
      norm_num at heq
    cases hfalse

end Sub.S2192s14
