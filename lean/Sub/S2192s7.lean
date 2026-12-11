import Mathlib
import Audit.A2192
import Audit.A2192s7

set_option autoImplicit false

namespace Sub.S2192s7

theorem solution : Audit.A2192.claim_7 ↔ Audit.A2192s7.claim_1 := by
  have hfalse1 : ¬ Audit.A2192.claim_7 := Audit.A2192.refute_claim_7
  have hfalse2 : ¬ Audit.A2192s7.claim_1 := by
    intro h
    have hdeg : ∀ v : Fin 1, Audit.A2192s7.degOf (⊥ : SimpleGraph (Fin 1)) v = 0 := by
      intro v
      simp [Audit.A2192s7.degOf]
    have hdist : ∀ v : Fin 1, (⊥ : SimpleGraph (Fin 1)).dist 0 v = 0 := by
      intro v
      have hv : v = 0 := by
        ext
        rw [Fin.val_zero]
        exact Nat.lt_one_iff.mp v.isLt
      subst hv
      simp
    have hbethe : Audit.A2192s7.IsBetheTree 0 2 (⊥ : SimpleGraph (Fin 1)) := by
      refine ⟨SimpleGraph.IsTree.of_subsingleton, 0, hdeg 0, ?_, ?_, ?_⟩
      · intro v
        rw [hdist v]
        norm_num
      · intro v h1 h2
        omega
      · intro v hv
        rw [hdist v] at hv
        norm_num at hv
    obtain ⟨hspec, -, -⟩ := h 0 0 2 1 (⊥ : SimpleGraph (Fin 1)) (by norm_num) (by norm_num) hbethe
    have hmA : Audit.A2192s7.AalphaMat 0 (⊥ : SimpleGraph (Fin 1)) = 0 := by
      ext u v
      have huv : u = v := by
        ext
        have hu := u.isLt
        have hv := v.isLt
        omega
      subst huv
      simp [Audit.A2192s7.AalphaMat, Audit.A2192s7.degOf]
    have hmT : Audit.A2192s7.TjMat 0 0 2 1 = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Audit.A2192s7.TjMat, Audit.A2192s7.TkMat, Matrix.submatrix_apply]
    rw [Fin.sum_univ_two] at hspec
    have hcard := congrArg Multiset.card hspec
    simp [hmA, hmT, Audit.A2192s7.specMultiset, Audit.A2192s7.multFactor, Matrix.charpoly_zero] at hcard
  exact ⟨fun h => absurd h hfalse1, fun h => absurd h hfalse2⟩

end Sub.S2192s7
