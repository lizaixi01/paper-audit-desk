import Mathlib
import Audit.A2363
import Audit.A2363s1

set_option autoImplicit false

namespace Sub.S2363s1

theorem solution : Audit.A2363.claim_1 ↔ Audit.A2363s1.claim_1 := by
  have hnot_left : ¬ Audit.A2363.claim_1 := Audit.A2363.refute_claim_1
  have hcenter : ∀ (m : ℕ) (x : Sum (Fin 1) (Fin m) → ℝ),
      Matrix.mulVec
        (Audit.A2363s1.alphaMatrix (1 / 2)
          (Audit.A2363s1.completeBipartiteAdj 1 m)
          (Audit.A2363s1.completeBipartiteDegree 1 m)) x (Sum.inl 0) =
        (m : ℝ) * x (Sum.inl 0) / 2 + (1 / 2) * (∑ j : Fin m, x (Sum.inr j)) := by
    intro m x
    show (∑ j : Sum (Fin 1) (Fin m),
        Audit.A2363s1.alphaMatrix (1 / 2)
          (Audit.A2363s1.completeBipartiteAdj 1 m)
          (Audit.A2363s1.completeBipartiteDegree 1 m) (Sum.inl 0) j * x j) =
      (m : ℝ) * x (Sum.inl 0) / 2 + (1 / 2) * (∑ j : Fin m, x (Sum.inr j))
    simp [Fintype.sum_sum_type, Fin.sum_univ_one,
      Audit.A2363s1.alphaMatrix, Audit.A2363s1.completeBipartiteAdj,
      Audit.A2363s1.completeBipartiteDegree, Matrix.diagonal,
      ← Finset.mul_sum] <;> ring_nf
  have hleaf : ∀ (m : ℕ) (x : Sum (Fin 1) (Fin m) → ℝ) (j : Fin m),
      Matrix.mulVec
        (Audit.A2363s1.alphaMatrix (1 / 2)
          (Audit.A2363s1.completeBipartiteAdj 1 m)
          (Audit.A2363s1.completeBipartiteDegree 1 m)) x (Sum.inr j) =
        x (Sum.inr j) / 2 + x (Sum.inl 0) / 2 := by
    intro m x j
    show (∑ k : Sum (Fin 1) (Fin m),
        Audit.A2363s1.alphaMatrix (1 / 2)
          (Audit.A2363s1.completeBipartiteAdj 1 m)
          (Audit.A2363s1.completeBipartiteDegree 1 m) (Sum.inr j) k * x k) =
      x (Sum.inr j) / 2 + x (Sum.inl 0) / 2
    simp [Fintype.sum_sum_type, Fin.sum_univ_one,
      Audit.A2363s1.alphaMatrix, Audit.A2363s1.completeBipartiteAdj,
      Audit.A2363s1.completeBipartiteDegree, Matrix.diagonal,
      ← Finset.mul_sum] <;> ring_nf
  have hnot_right : ¬ Audit.A2363s1.claim_1 := by
    intro hclaim
    have h2 := hclaim 2 (by norm_num)
    have hcast : ((3 * 2 ^ 2 + 1 : ℕ) : ℝ) = 13 := by norm_num
    have hbdd : BddAbove {r : ℝ | ∃ x : Sum (Fin 1) (Fin (3 * 2 ^ 2 + 1)) → ℝ,
        x ≠ 0 ∧ Matrix.mulVec
          (Audit.A2363s1.alphaMatrix (1 / 2)
            (Audit.A2363s1.completeBipartiteAdj 1 (3 * 2 ^ 2 + 1))
            (Audit.A2363s1.completeBipartiteDegree 1 (3 * 2 ^ 2 + 1))) x =
          fun i => r * x i} := by
      refine ⟨7, ?_⟩
      intro r hr
      obtain ⟨x, hx0, hxeq⟩ := hr
      have hc_eq0 : Matrix.mulVec
          (Audit.A2363s1.alphaMatrix (1 / 2)
            (Audit.A2363s1.completeBipartiteAdj 1 (3 * 2 ^ 2 + 1))
            (Audit.A2363s1.completeBipartiteDegree 1 (3 * 2 ^ 2 + 1)))
          x (Sum.inl 0) = r * x (Sum.inl 0) := congrFun hxeq (Sum.inl 0)
      rw [hcenter] at hc_eq0
      rw [hcast] at hc_eq0
      have hc2 : 2 * r * x (Sum.inl 0) =
          13 * x (Sum.inl 0) + ∑ j : Fin (3 * 2 ^ 2 + 1), x (Sum.inr j) := by
        linarith [hc_eq0]
      have hleaf_eq : ∀ j : Fin (3 * 2 ^ 2 + 1),
          2 * r * x (Sum.inr j) = x (Sum.inr j) + x (Sum.inl 0) := by
        intro j
        have hj : Matrix.mulVec
            (Audit.A2363s1.alphaMatrix (1 / 2)
              (Audit.A2363s1.completeBipartiteAdj 1 (3 * 2 ^ 2 + 1))
              (Audit.A2363s1.completeBipartiteDegree 1 (3 * 2 ^ 2 + 1)))
            x (Sum.inr j) = r * x (Sum.inr j) := congrFun hxeq (Sum.inr j)
        rw [hleaf] at hj
        linarith [hj]
      have hsum2 : 2 * r * (∑ j : Fin (3 * 2 ^ 2 + 1), x (Sum.inr j)) =
          (∑ j : Fin (3 * 2 ^ 2 + 1), x (Sum.inr j)) + 13 * x (Sum.inl 0) := by
        have hsum_eq : (∑ j : Fin (3 * 2 ^ 2 + 1), 2 * r * x (Sum.inr j)) =
            ∑ j : Fin (3 * 2 ^ 2 + 1), (x (Sum.inr j) + x (Sum.inl 0)) := by
          apply Finset.sum_congr rfl
          intro j _
          exact hleaf_eq j
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_eq
        rw [hcast] at hsum_eq
        linarith [hsum_eq]
      by_cases hc0 : x (Sum.inl 0) = 0
      · by_cases hrhalf : r = 1 / 2
        · linarith
        · exfalso
          apply hx0
          funext i
          cases i with
          | inl a =>
              have ha : a = 0 := Subsingleton.elim a 0
              subst ha
              simp [hc0]
          | inr j =>
              have hxj : x (Sum.inr j) = 0 := by
                have hfactor : (2 * r - 1) * x (Sum.inr j) = 0 := by
                  linarith [hleaf_eq j, hc0]
                rcases mul_eq_zero.mp hfactor with hh | hh
                · exfalso
                  apply hrhalf
                  linarith
                · exact hh
              simp [hxj]
      · by_cases hrhalf : r = 1 / 2
        · exfalso
          subst hrhalf
          have hc_zero : x (Sum.inl 0) = 0 := by linarith [hc2, hsum2]
          exact hc0 hc_zero
        · have hquad : (4 * r ^ 2 - 28 * r) * x (Sum.inl 0) = 0 := by
            linear_combination (2 * r - 1) * hc2 + hsum2
          have hfactor : 4 * r ^ 2 - 28 * r = 0 := by
            rcases mul_eq_zero.mp hquad with hh | hh
            · exact hh
            · exact absurd hh hc0
          have hfactor2 : 4 * r * (r - 7) = 0 := by
            linear_combination hfactor
          rcases mul_eq_zero.mp hfactor2 with hh | hh
          · linarith
          · linarith
    have h7mem : (7 : ℝ) ∈ {r : ℝ | ∃ x : Sum (Fin 1) (Fin (3 * 2 ^ 2 + 1)) → ℝ,
        x ≠ 0 ∧ Matrix.mulVec
          (Audit.A2363s1.alphaMatrix (1 / 2)
            (Audit.A2363s1.completeBipartiteAdj 1 (3 * 2 ^ 2 + 1))
            (Audit.A2363s1.completeBipartiteDegree 1 (3 * 2 ^ 2 + 1))) x =
          fun i => r * x i} := by
      refine ⟨fun i => match i with | Sum.inl _ => (13 : ℝ) | Sum.inr _ => 1, ?_, ?_⟩
      · intro hzero
        have hz := congrFun hzero (Sum.inl 0)
        change (13 : ℝ) = 0 at hz
        norm_num at hz
      · funext i
        cases i with
        | inl a =>
            have ha : a = 0 := Subsingleton.elim a 0
            subst ha
            rw [hcenter] <;> simp <;> norm_num
        | inr j =>
            rw [hleaf] <;> simp <;> norm_num
    have hle : (7 : ℝ) ≤ Audit.A2363s1.largestEigenvalue
        (Audit.A2363s1.alphaMatrix (1 / 2)
          (Audit.A2363s1.completeBipartiteAdj 1 (3 * 2 ^ 2 + 1))
          (Audit.A2363s1.completeBipartiteDegree 1 (3 * 2 ^ 2 + 1))) :=
      le_csSup hbdd h7mem
    rw [h2] at hle
    norm_num at hle
  constructor
  · intro h
    exact absurd h hnot_left
  · intro h
    exact absurd h hnot_right

end Sub.S2363s1
