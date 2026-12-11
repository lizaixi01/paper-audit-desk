import Mathlib
import Audit.A2192
import Audit.A2192s2

set_option autoImplicit false

namespace Sub.S2192s2

theorem solution : Audit.A2192.claim_2 ↔ Audit.A2192s2.claim_1 := by
  have hfalse1 : ¬ Audit.A2192.claim_2 := Audit.A2192.refute_claim_2
  have hfalse2 : ¬ Audit.A2192s2.claim_1 := by
    intro hclaim
    letI : DecidableRel (⊥ : SimpleGraph (Fin 1)).Adj := fun _ _ => Classical.propDecidable _
    have ht : (⊥ : SimpleGraph (Fin 1)).IsTree := SimpleGraph.IsTree.of_subsingleton
    obtain ⟨hle, heqiff⟩ := hclaim 1 (Fin 1) (⊥ : SimpleGraph (Fin 1)) ht (by simp) 1 (by norm_num) (by norm_num)
    have hdeg : ∀ v : Fin 1, (⊥ : SimpleGraph (Fin 1)).degree v = 0 :=
      fun v => SimpleGraph.degree_eq_zero_of_subsingleton v
    have hm : Audit.A2192s2.aAlphaMatrix (⊥ : SimpleGraph (Fin 1)) 1 = 0 := by
      ext i j
      simp [Audit.A2192s2.aAlphaMatrix, hdeg]
    have hstar : Audit.A2192s2.isStarGraph (⊥ : SimpleGraph (Fin 1)) := by
      refine ⟨0, fun u v => ?_⟩
      have hu : u = 0 := Subsingleton.elim u 0
      have hv : v = 0 := Subsingleton.elim v 0
      subst hu
      subst hv
      simp
    have hspec : Audit.A2192s2.spectralRad (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
      have hh : (0 : Matrix (Fin 1) (Fin 1) ℝ).IsHermitian := by simp
      have heig : ∀ i : Fin 1, hh.eigenvalues i = 0 := by
        intro i
        have hmul := hh.mulVec_eigenvectorBasis i
        simp only [Matrix.zero_mulVec] at hmul
        have hvne := hh.eigenvectorBasis.toBasis.ne_zero i
        have hvne2 : (hh.eigenvectorBasis i : Fin 1 → ℝ) ≠ 0 := by
          simpa using hvne
        rcases smul_eq_zero.mp hmul.symm with hzero | hvzero
        · simpa using hzero
        · exact absurd hvzero hvne2
      unfold Audit.A2192s2.spectralRad
      rw [dif_pos hh]
      apply le_antisymm
      · apply Finset.sup'_le
        intro i _
        simp [heig i]
      · have hle : hh.eigenvalues (0 : Fin 1) ≤ Finset.univ.sup' _ hh.eigenvalues :=
          Finset.le_sup' _ (Finset.mem_univ (0 : Fin 1))
        rw [heig 0] at hle
        exact hle
    have heq := heqiff.mpr hstar
    rw [hm, hspec] at heq
    norm_num at heq
  constructor
  · intro h
    exact absurd h hfalse1
  · intro h
    exact absurd h hfalse2

end Sub.S2192s2
