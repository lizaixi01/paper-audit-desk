import Mathlib
import Audit.A2157

set_option autoImplicit false

namespace Sub.S2451

theorem solution : ¬ Audit.A2157.claim_9 := by
  let G : SimpleGraph (Fin 3) :=
    SimpleGraph.fromRel (fun a b : Fin 3 => a.val = 0 ∧ b.val = 1)
  have hadj : ∀ a b : Fin 3, G.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
    intro a b
    rw [SimpleGraph.fromRel_adj]
    fin_cases a <;> fin_cases b <;> simp
  have hdeg0 : ∀ [DecidableRel G.Adj], G.degree 0 = 1 := by
    intro _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset 0 = {1} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, hadj]
      fin_cases w <;> simp
    rw [hs, Finset.card_singleton]
  have hdeg1 : ∀ [DecidableRel G.Adj], G.degree 1 = 1 := by
    intro _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset 1 = {0} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, hadj]
      fin_cases w <;> simp
    rw [hs, Finset.card_singleton]
  have hdeg2 : ∀ [DecidableRel G.Adj], G.degree 2 = 0 := by
    intro _
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset 2 = ∅ := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, hadj]
      fin_cases w <;> simp
    rw [hs, Finset.card_empty]
  have hmax : ∀ [DecidableRel G.Adj], G.maxDegree = 1 := by
    intro _
    apply le_antisymm
    · refine SimpleGraph.maxDegree_le_of_forall_degree_le G 1 fun v => ?_
      fin_cases v
      · simp [hdeg0]
      · simp [hdeg1]
      · simp [hdeg2]
    · rw [← hdeg0]
      exact SimpleGraph.degree_le_maxDegree G 0
  have hmat : Audit.A2157.matAα G (1 / 2 : ℝ) =
      !![(1 / 2 : ℝ), 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 0] := by
    ext i j
    unfold Audit.A2157.matAα Audit.A2157.matDeg Audit.A2157.matAdj
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
      SimpleGraph.adjMatrix_apply]
    fin_cases i <;> fin_cases j <;>
      simp [hadj, hdeg0, hdeg1, hdeg2] <;> norm_num
  have hcp : (Audit.A2157.matAα G (1 / 2 : ℝ)).charpoly =
      Polynomial.X ^ 2 * (Polynomial.X - 1) := by
    have h12 : Polynomial.C (1 / 2 : ℝ) + Polynomial.C (1 / 2 : ℝ) = 1 := by
      rw [← Polynomial.C_add]
      norm_num
    rw [hmat, Matrix.charpoly, Matrix.det_fin_three]
    simp [Matrix.charmatrix_apply]
    rw [← h12]
    ring
  have hsr : Audit.A2157.spectralRadius (Audit.A2157.matAα G (1 / 2 : ℝ)) = 1 := by
    unfold Audit.A2157.spectralRadius
    have he : {r : ℝ | ∃ μ : ℂ,
        ((Audit.A2157.matAα G (1 / 2 : ℝ)).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ ∧ r = ‖μ‖} =
        {0, 1} := by
      rw [hcp]
      ext r
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_X, Polynomial.map_one, Polynomial.IsRoot, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one,
        mul_eq_zero, pow_eq_zero_iff, Ne, OfNat.ofNat_ne_zero, not_false_eq_true,
        sub_eq_zero, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨μ, hμ | hμ, rfl⟩
        · left; simp [hμ]
        · right; simp [hμ]
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, by simp⟩
        · exact ⟨1, Or.inr rfl, by simp⟩
    rw [he]
    apply le_antisymm
    · refine csSup_le ⟨0, Set.mem_insert _ _⟩ ?_
      rintro r (rfl | rfl) <;> norm_num
    · exact le_csSup ⟨1, by rintro r (rfl | rfl) <;> norm_num⟩ (Set.mem_insert_of_mem _ rfl)
  intro h
  obtain ⟨_, _, himp⟩ := h 3 G (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  have hmax_eq : ∀ [DecidableRel G.Adj], (G.maxDegree : ℝ) = 1 := by
    intro _
    rw [hmax]
    norm_num
  simp only [hmax_eq] at himp
  rcases himp hsr with hhalf | hreg
  · norm_num at hhalf
  · have h2 := hreg 2
    simp only [hdeg2, hmax] at h2
    exact absurd h2 (by norm_num)

end Sub.S2451
