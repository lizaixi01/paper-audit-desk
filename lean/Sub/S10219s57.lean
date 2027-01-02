import Mathlib
import Audit.A10219
import Audit.A10219s57

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s57

open scoped BigOperators Matrix Matrix.Norms.L2Operator

private lemma euc_norm_eq_vectorNorm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ‖v‖ = Audit.A10219s57.vectorNorm v := by
  rw [EuclideanSpace.norm_eq, Audit.A10219s57.vectorNorm]
  congr 1; refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma opNorm_eq_matrixOpNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ = Audit.A10219s57.matrixOperatorNorm A := by
  unfold Audit.A10219s57.matrixOperatorNorm
  set S : Set ℝ := {c : ℝ | ∃ v : Fin n → ℝ,
    Audit.A10219s57.vectorNorm v ≤ 1 ∧
    c = Audit.A10219s57.vectorNorm (fun i : Fin m => ∑ j : Fin n, A i j * v j)}
  have hmul : ∀ v : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin A v‖ =
        Audit.A10219s57.vectorNorm (fun i : Fin m => ∑ j : Fin n, A i j * v j) := by
    intro v
    rw [euc_norm_eq_vectorNorm]
    rfl
  have h0mem : (0 : ℝ) ∈ S := ⟨0, by simp [Audit.A10219s57.vectorNorm],
    by simp [Audit.A10219s57.vectorNorm]⟩
  have hne : S.Nonempty := ⟨0, h0mem⟩
  have hle : ∀ c ∈ S, c ≤ ‖A‖ := by
    rintro c ⟨v, hv, rfl⟩
    let ve : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm v
    have hve : ‖ve‖ ≤ 1 := by
      rw [euc_norm_eq_vectorNorm]; exact hv
    have hbound := Matrix.l2_opNorm_mulVec A ve
    calc Audit.A10219s57.vectorNorm (fun i => ∑ j, A i j * v j)
        = ‖Matrix.toEuclideanLin A ve‖ := (hmul ve).symm
      _ ≤ ‖A‖ * ‖ve‖ := hbound
      _ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hve (norm_nonneg A)
      _ = ‖A‖ := mul_one _
  have hbdd : BddAbove S := ⟨‖A‖, hle⟩
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ ?_ ?_
    · have h0mem : (0 : ℝ) ∈ S := ⟨0, by simp [Audit.A10219s57.vectorNorm],
        by simp [Audit.A10219s57.vectorNorm]⟩
      exact le_csSup hbdd h0mem
    · intro ve
      by_cases h0 : ‖ve‖ = 0
      · rw [norm_eq_zero.mp h0, map_zero, norm_zero, norm_zero, mul_zero]
      · have hpos : 0 < ‖ve‖ := lt_of_le_of_ne (norm_nonneg ve) (Ne.symm h0)
        let u : EuclideanSpace ℝ (Fin n) := (‖ve‖⁻¹) • ve
        have hu : ‖u‖ = 1 := by
          simp [u, norm_smul, inv_mul_cancel₀ h0]
        have hmem : ‖Matrix.toEuclideanLin A u‖ ∈ S :=
          ⟨u, by rw [← euc_norm_eq_vectorNorm, hu], hmul u⟩
        have hsup : ‖Matrix.toEuclideanLin A u‖ ≤ sSup S := le_csSup hbdd hmem
        have hscale : ‖Matrix.toEuclideanLin A u‖ = ‖ve‖⁻¹ * ‖Matrix.toEuclideanLin A ve‖ := by
          simp [u, map_smul, norm_smul]
        rw [hscale] at hsup
        have := mul_le_mul_of_nonneg_left hsup hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ h0, one_mul, mul_comm] at this
  · exact csSup_le hne hle

private lemma nuc_eq_matrixNuclearNorm {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A10219.nuc X = Audit.A10219s57.matrixNuclearNorm X := by
  unfold Audit.A10219.nuc Audit.A10219s57.matrixNuclearNorm
  congr 1; ext a
  simp only [Set.mem_ofPred_eq, opNorm_eq_matrixOpNorm, Audit.A10219.pairing,
    Audit.A10219s57.matrixInner]

private lemma pairing_sub {m n : ℕ} (W Y X : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A10219.pairing W (Y - X) =
      Audit.A10219s57.matrixInner W Y - Audit.A10219s57.matrixInner W X := by
  simp only [Audit.A10219.pairing, Audit.A10219s57.matrixInner, Matrix.sub_apply,
    mul_sub, Finset.sum_sub_distrib]

private lemma subgrad_iff {m n : ℕ} (X W : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A10219.nucSubgrad X W ↔
      Audit.A10219s57.IsSubgradient Audit.A10219s57.matrixNuclearNorm X W := by
  simp only [Audit.A10219.nucSubgrad, Audit.A10219s57.IsSubgradient,
    nuc_eq_matrixNuclearNorm, pairing_sub]

private lemma agrees_iff_sampling {m n : ℕ} (S : Finset (Fin m × Fin n))
    (X M : Matrix (Fin m) (Fin n) ℝ) :
    Audit.A10219.agrees S X M ↔
      Audit.A10219s57.sampling S X = Audit.A10219s57.sampling S M := by
  constructor
  · intro h; funext ⟨⟨i, j⟩, hij⟩; exact h i j hij
  · intro h i j hij; exact congr_fun h ⟨(i, j), hij⟩

theorem solution : Audit.A10219.claim_57 ↔ Audit.A10219s57.claim_1 := by
  constructor
  · intro h n1 n2 M X Ω hX ⟨dual, hsub⟩
    refine ⟨hX, ?_⟩
    intro Z hZ
    have hW : Audit.A10219.supported Ω (Audit.A10219s57.samplingAdjoint Ω dual) := by
      intro i j hij; simp [Audit.A10219s57.samplingAdjoint, hij]
    rw [← nuc_eq_matrixNuclearNorm, ← nuc_eq_matrixNuclearNorm]
    exact h n1 n2 Ω M X (Audit.A10219s57.samplingAdjoint Ω dual)
      ((agrees_iff_sampling Ω X M).mpr hX) hW ((subgrad_iff X _).mpr hsub)
      Z ((agrees_iff_sampling Ω Z M).mpr hZ)
  · intro h m n S M X W hX hW hsub Y hY
    let dual : S → ℝ := fun p => W p.1.1 p.1.2
    have hWeq : W = Audit.A10219s57.samplingAdjoint S dual := by
      ext i j
      by_cases hij : (i, j) ∈ S
      · simp [Audit.A10219s57.samplingAdjoint, hij, dual]
      · simp [Audit.A10219s57.samplingAdjoint, hij, hW i j hij]
    rw [hWeq] at hsub
    have hsol := h m n M X S ((agrees_iff_sampling S X M).mp hX)
      ⟨dual, (subgrad_iff X _).mp hsub⟩
    rw [nuc_eq_matrixNuclearNorm, nuc_eq_matrixNuclearNorm]
    exact hsol.2 Y ((agrees_iff_sampling S Y M).mp hY)

end Sub.S10219s57
