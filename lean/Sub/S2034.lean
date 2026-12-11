import Mathlib
import Audit.A1671

set_option autoImplicit false

namespace Sub.S2034

theorem solution : ¬ Audit.A1671.claim_1 := by
  classical
  let : DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj := fun _ _ => Classical.propDecidable _
  have hp : SimpleGraph.pathGraph 2 = (⊤ : SimpleGraph (Fin 2)) := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [SimpleGraph.pathGraph_adj]
  have ht : (⊤ : SimpleGraph (Fin 2)).IsTree := by
    rw [← hp]
    exact SimpleGraph.isTree_pathGraph.mpr (by norm_num)
  have hd : ∀ v : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree v = 1 := by
    intro v
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    fin_cases v
    · refine ⟨1, by simp, ?_⟩
      intro w hw
      fin_cases w <;> simp_all
    · refine ⟨0, by simp, ?_⟩
      intro w hw
      fin_cases w <;> simp_all
  have hD : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by
    exact SimpleGraph.IsRegularOfDegree.maxDegree_eq _ hd
  have hm : Audit.A1671.matAα (⊤ : SimpleGraph (Fin 2)) 1 = 1 := by
    simp only [Audit.A1671.matAα, one_smul, sub_self, zero_smul, add_zero]
    unfold Audit.A1671.matDeg
    rw [← Matrix.diagonal_one]
    congr 1
    funext v
    change ((⊤ : SimpleGraph (Fin 2)).degree v : ℝ) = 1
    rw [hd]
    norm_num
  have hs : Audit.A1671.spectralRadius (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    unfold Audit.A1671.spectralRadius
    have he : {r : ℝ | ∃ μ : ℂ,
        ((1 : Matrix (Fin 2) (Fin 2) ℝ).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧
          r = ‖μ‖} = {1} := by
      ext r
      simp only [Matrix.charpoly_one, Fintype.card_fin, Polynomial.map_pow,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
        Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_one, sq_eq_zero_iff, sub_eq_zero,
        Set.mem_ofPred_eq, Set.mem_singleton_iff]
      simp
    rw [he, csSup_singleton]
  intro h
  have hb := h 2 (⊤ : SimpleGraph (Fin 2)) 1 (by norm_num) ht
    (by norm_num) (by norm_num)
  simp [hm, hs, hD] at hb

end Sub.S2034
