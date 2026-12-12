import Mathlib
import Audit.A1671

set_option autoImplicit false

namespace Sub.S2456

open Classical

noncomputable def sj1671_G : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun u v => (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))

lemma sj1671_deg0 : sj1671_G.degree (0 : Fin 3) = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨1, by simp [sj1671_G], ?_⟩
  intro w hw
  fin_cases w <;> simp_all [sj1671_G]

lemma sj1671_deg1 : sj1671_G.degree (1 : Fin 3) = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨0, by simp [sj1671_G], ?_⟩
  intro w hw
  fin_cases w <;> simp_all [sj1671_G]

lemma sj1671_deg2 : sj1671_G.degree (2 : Fin 3) = 0 := by
  rw [SimpleGraph.degree_eq_zero_iff_notMem_support]
  simp [SimpleGraph.support, sj1671_G]

lemma sj1671_max : sj1671_G.maxDegree = 1 := by
  apply le_antisymm
  · apply SimpleGraph.maxDegree_le_of_forall_degree_le
    intro v
    fin_cases v
    · simpa using sj1671_deg0.le
    · simpa using sj1671_deg1.le
    · have h2 : sj1671_G.degree (2 : Fin 3) ≤ 1 := by
        rw [sj1671_deg2]
        norm_num
      simpa using h2
  · have h := SimpleGraph.degree_le_maxDegree (G := sj1671_G) (0 : Fin 3)
    rw [sj1671_deg0] at h
    exact h

-- alpha = 0：A_alpha = A（邻接矩阵），全整数元素
lemma sj1671_mat : Audit.A1671.matAα sj1671_G (0 : ℝ) =
    !![(0:ℝ), 1, 0; 1, 0, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Audit.A1671.matAα, Audit.A1671.matDeg, Audit.A1671.matAdj,
      Matrix.diagonal, SimpleGraph.adjMatrix_apply, sj1671_G]

lemma sj1671_char : (Audit.A1671.matAα sj1671_G (0 : ℝ)).charpoly =
    Polynomial.X ^ 3 - Polynomial.X := by
  rw [sj1671_mat, Matrix.charpoly]
  simp [Matrix.det_fin_three]
  ring

lemma sj1671_spec : Audit.A1671.spectralRadius (Audit.A1671.matAα sj1671_G (0 : ℝ)) = 1 := by
  unfold Audit.A1671.spectralRadius
  rw [sj1671_char]
  have hroots : {r : ℝ | ∃ μ : ℂ,
      ((Polynomial.X ^ 3 - Polynomial.X : Polynomial ℝ).map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖} = ({0, 1} : Set ℝ) := by
    ext r
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X] at hμ
      have hf : μ * (μ - 1) * (μ + 1) = 0 := by
        rw [← hμ]
        ring
      rcases mul_eq_zero.mp hf with h01 | hp1
      · rcases mul_eq_zero.mp h01 with h0 | hm1
        · have : μ = 0 := h0
          simp [this]
        · have : μ = 1 := by
            calc μ = (μ - 1) + 1 := by ring
                 _ = 0 + 1 := by rw [hm1]
                 _ = 1 := by ring
          simp [this]
      · have : μ = -1 := by
          calc μ = (μ + 1) - 1 := by ring
               _ = 0 - 1 := by rw [hp1]
               _ = -1 := by ring
        simp [this]
    · intro hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact ⟨0, by simp, by simp⟩
      · exact ⟨1, by simp, by simp⟩
  rw [hroots]
  norm_num [csSup_pair]

lemma sj1671_notreg : ¬ sj1671_G.IsRegularOfDegree 1 := by
  intro hr
  have h := hr.degree_eq (2 : Fin 3)
  rw [sj1671_deg2] at h
  norm_num at h

theorem solution : ¬ Audit.A1671.claim_9 := by
  intro h
  have hb := h 3 sj1671_G (0 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  simp only at hb
  rw [sj1671_max] at hb
  obtain ⟨_, _, heq⟩ := hb
  have heq1 : Audit.A1671.spectralRadius (Audit.A1671.matAα sj1671_G 0) = ((1 : ℕ) : ℝ) := by
    rw [sj1671_spec]
    norm_num
  have hconcl := heq heq1
  rcases hconcl with hzero | hreg
  · norm_num at hzero
  · exact sj1671_notreg hreg

end Sub.S2456
