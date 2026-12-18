import Mathlib
import Audit.A5851

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7400

theorem prove_claim_1 : Audit.A5851.claim_1 := by
  intro n1 n2 r m M μB u v hSVD hBdd h1 h2
  obtain ⟨hμ, -⟩ := hBdd
  have hμpos : (0:ℝ) < μB := lt_of_lt_of_le zero_lt_one hμ
  dsimp only
  set n : ℕ := max n1 n2 with hn
  by_cases hcase : n = 1
  · refine ⟨1, one_pos, ?_⟩
    intro _
    rw [hcase]
    simp
  · have hn2 : 2 ≤ n := by
      have hpos : 0 < n := lt_of_lt_of_le h1 (by rw [hn]; exact le_max_left n1 n2)
      omega
    have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hden : 0 < μB^4 * (n:ℝ) * (Real.log (n:ℝ))^2 := by positivity
    refine ⟨((m:ℝ)+1)/(μB^4 * (n:ℝ) * (Real.log (n:ℝ))^2), by positivity, ?_⟩
    intro hge
    have hprod : ((m:ℝ)+1)/(μB^4 * (n:ℝ) * (Real.log (n:ℝ))^2) * μB^4 * (n:ℝ) * (Real.log (n:ℝ))^2 = (m:ℝ)+1 := by
      calc ((m:ℝ)+1)/(μB^4 * (n:ℝ) * (Real.log (n:ℝ))^2) * μB^4 * (n:ℝ) * (Real.log (n:ℝ))^2
          = ((m:ℝ)+1)/(μB^4 * (n:ℝ) * (Real.log (n:ℝ))^2) * (μB^4 * (n:ℝ) * (Real.log (n:ℝ))^2) := by ring
        _ = (m:ℝ)+1 := div_mul_cancel₀ _ (ne_of_gt hden)
    linarith [hge, hprod]

theorem prove_claim_2 : Audit.A5851.claim_2 := by
  intro n1 n2 r m M μ u v hSVD hBdd h1 h2
  obtain ⟨hμ, -⟩ := hBdd
  have hμpos : (0:ℝ) < μ := lt_of_lt_of_le zero_lt_one hμ
  obtain ⟨σ, hσnn, hM, hu, hv⟩ := hSVD
  classical
  dsimp only
  set n : ℕ := max n1 n2 with hn
  by_cases hcase : n = 1
  · refine ⟨1, one_pos, ?_⟩
    intro _
    rw [hcase]
    simp
  · by_cases hr : r = 0
    · have hM0 : M = 0 := by
        ext i j
        subst hr
        have h := hM i j
        simpa using h
      have hnonneg : ∀ X : Matrix (Fin n1) (Fin n2) ℝ, 0 ≤ Audit.A5851.mcNuclear X := by
        intro X
        exact Finsupp.sum_nonneg (fun i _ => LinearMap.singularValues_nonneg (T := Audit.A5851.mcLin X) i)
      have hmc0 : Audit.A5851.mcNuclear (0 : Matrix (Fin n1) (Fin n2) ℝ) = 0 := by
        have h0lin : Audit.A5851.mcLin (0 : Matrix (Fin n1) (Fin n2) ℝ) = 0 := by
          ext x
          simp [Audit.A5851.mcLin]
        unfold Audit.A5851.mcNuclear
        rw [h0lin, LinearMap.singularValues_zero]
        simp
      have hzero : ∀ X : Matrix (Fin n1) (Fin n2) ℝ, Audit.A5851.mcNuclear X = 0 → X = 0 := by
        intro X hX
        have hsv : (Audit.A5851.mcLin X).singularValues = 0 := by
          ext i
          have hsum : ∑ i ∈ (Audit.A5851.mcLin X).singularValues.support, (Audit.A5851.mcLin X).singularValues i = 0 := hX
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => LinearMap.singularValues_nonneg (T := Audit.A5851.mcLin X) i)).mp hsum
          by_cases hi : i ∈ (Audit.A5851.mcLin X).singularValues.support
          · exact hall i hi
          · exact Finsupp.notMem_support_iff.mp hi
        have hlin : Audit.A5851.mcLin X = 0 := (LinearMap.singularValues_eq_zero_iff (Audit.A5851.mcLin X)).mp hsv
        have hmv : X.mulVecLin = 0 := by
          apply LinearMap.ext
          intro x
          have harg : (EuclideanSpace.equiv (Fin n2) ℝ) (WithLp.toLp 2 x) = x := rfl
          have hx := congrArg (fun f : EuclideanSpace ℝ (Fin n2) →ₗ[ℝ] EuclideanSpace ℝ (Fin n1) =>
              (EuclideanSpace.equiv (Fin n1) ℝ) (f ((EuclideanSpace.equiv (Fin n2) ℝ).symm x))) hlin
          simpa [Audit.A5851.mcLin, harg] using hx
        have htolin : Matrix.toLin' X = 0 := by
          rw [Matrix.toLin'_apply']
          exact hmv
        exact Matrix.toLin'.injective (by rw [htolin]; simp)
      have huniq : ∀ Ω : Finset (Fin n1 × Fin n2), Audit.A5851.mcUniqueMin Ω (0 : Matrix (Fin n1) (Fin n2) ℝ) := by
        intro Ω
        constructor
        · intro X _
          rw [hmc0]
          exact hnonneg X
        · intro X _ h0
          exact hzero X (h0.trans hmc0)
      refine ⟨1, one_pos, ?_⟩
      intro _
      have huniqM : ∀ Ω : Finset (Fin n1 × Fin n2), Audit.A5851.mcUniqueMin Ω M := by
        intro Ω
        rw [hM0]
        exact huniq Ω
      have hfilter : (Audit.A5851.mcSampleSpace (m := n1) (n := n2) m).filter (fun Ω => Audit.A5851.mcUniqueMin Ω M) = Audit.A5851.mcSampleSpace (m := n1) (n := n2) m :=
        Finset.filter_true_of_mem (fun Ω _ => huniqM Ω)
      rw [hfilter]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
      have hn2 : 2 ≤ n := by
        have hpos : 0 < n := lt_of_lt_of_le h1 (by rw [hn]; exact le_max_left n1 n2)
        omega
      have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn2)
      have hden : 0 < μ^2 * (n:ℝ) * (r:ℝ) * (Real.log (n:ℝ))^6 := by positivity
      refine ⟨((m:ℝ)+1)/(μ^2 * (n:ℝ) * (r:ℝ) * (Real.log (n:ℝ))^6), by positivity, ?_⟩
      intro hge
      have hprod : ((m:ℝ)+1)/(μ^2 * (n:ℝ) * (r:ℝ) * (Real.log (n:ℝ))^6) * μ^2 * (n:ℝ) * (r:ℝ) * (Real.log (n:ℝ))^6 = (m:ℝ)+1 := by
        calc ((m:ℝ)+1)/(μ^2 * (n:ℝ) * (r:ℝ) * (Real.log (n:ℝ))^6) * μ^2 * (n:ℝ) * (r:ℝ) * (Real.log (n:ℝ))^6
            = ((m:ℝ)+1)/(μ^2 * (n:ℝ) * (r:ℝ) * (Real.log (n:ℝ))^6) * (μ^2 * (n:ℝ) * (r:ℝ) * (Real.log (n:ℝ))^6) := by ring
          _ = (m:ℝ)+1 := div_mul_cancel₀ _ (ne_of_gt hden)
      linarith [hge, hprod]

theorem prove_claim_5 : Audit.A5851.claim_5 := by
  intro n1 n2 r m M μ u v hSVD hBdd h1 h2
  have hprod : 0 < n1 * n2 := Nat.mul_pos h1 h2
  refine ⟨1, if m = 0 then Finset.univ else ∅, ?_⟩
  intro h
  obtain ⟨-, hcard, -⟩ := h
  exfalso
  by_cases hm0 : m = 0
  · rw [if_pos hm0] at hcard
    have huniv : (Finset.univ : Finset (Fin n1 × Fin n2)).card = n1 * n2 := by
      simp [Fintype.card_prod]
    omega
  · rw [if_neg hm0] at hcard
    simp only [Finset.card_empty] at hcard
    exact hm0 hcard.symm

end Sub.S7400
