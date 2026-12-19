import Mathlib
import Audit.A3800
import Audit.A3800s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3800s7

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3800.claim_7 ↔ Audit.A3800s7.claim_1 := by
  have key : ∀ (k d : ℕ) (Q : Fin k → Fin d → Bool) (x : Fin d → ℝ),
      Audit.A3800.grSignProjection Q x
        = Matrix.mulVec (Audit.A3800s7.constructQ k d Q) x := by
    intro k d Q x
    funext i
    simp only [Audit.A3800.grSignProjection, Matrix.mulVec, dotProduct,
      Audit.A3800s7.constructQ]
    apply Finset.sum_congr rfl
    intro j _
    cases h : Q i j <;> simp [h]
  have hev : ∀ (n d k : ℕ) (v : Fin n → Fin d → ℝ) (ε : ℝ)
      (Q : Fin k → Fin d → Bool),
      Audit.A3800.grJLEvent v ε Q ↔
        ∀ i j : Fin n,
          (1 - ε) * Audit.A3800s7.sqnorm d (v i - v j) ≤
            Audit.A3800s7.sqnorm k
              (Matrix.mulVec (Audit.A3800s7.constructQ k d Q) (v i)
                - Matrix.mulVec (Audit.A3800s7.constructQ k d Q) (v j)) ∧
          Audit.A3800s7.sqnorm k
            (Matrix.mulVec (Audit.A3800s7.constructQ k d Q) (v i)
              - Matrix.mulVec (Audit.A3800s7.constructQ k d Q) (v j)) ≤
            (1 + ε) * Audit.A3800s7.sqnorm d (v i - v j) := by
    intro n d k v ε Q
    simp only [Audit.A3800.grJLEvent, key, Audit.A3800.grSquareNorm,
      Audit.A3800s7.sqnorm]
  have hprob : ∀ (n d k : ℕ) (v : Fin n → Fin d → ℝ) (ε : ℝ),
      ((Audit.A3800.grJLSampleSpace (k := k) v ε).card : ℝ) /
        (Fintype.card (Audit.A3800.GrSign k d) : ℝ)
        = Audit.A3800s7.uniformProb k d
          {ω : Fin k → Fin d → Bool |
            ∀ i j : Fin n,
              (1 - ε) * Audit.A3800s7.sqnorm d (v i - v j) ≤
                Audit.A3800s7.sqnorm k
                  (Matrix.mulVec (Audit.A3800s7.constructQ k d ω) (v i)
                    - Matrix.mulVec (Audit.A3800s7.constructQ k d ω) (v j)) ∧
              Audit.A3800s7.sqnorm k
                (Matrix.mulVec (Audit.A3800s7.constructQ k d ω) (v i)
                  - Matrix.mulVec (Audit.A3800s7.constructQ k d ω) (v j)) ≤
                (1 + ε) * Audit.A3800s7.sqnorm d (v i - v j)} := by
    intro n d k v ε
    have hset : {ω : Fin k → Fin d → Bool |
        ∀ i j : Fin n,
          (1 - ε) * Audit.A3800s7.sqnorm d (v i - v j) ≤
            Audit.A3800s7.sqnorm k
              (Matrix.mulVec (Audit.A3800s7.constructQ k d ω) (v i)
                - Matrix.mulVec (Audit.A3800s7.constructQ k d ω) (v j)) ∧
          Audit.A3800s7.sqnorm k
            (Matrix.mulVec (Audit.A3800s7.constructQ k d ω) (v i)
              - Matrix.mulVec (Audit.A3800s7.constructQ k d ω) (v j)) ≤
            (1 + ε) * Audit.A3800s7.sqnorm d (v i - v j)}
        = ↑(Audit.A3800.grJLSampleSpace (k := k) v ε) := by
      ext ω
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Audit.A3800.grJLSampleSpace,
        Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hev n d k v ε ω).symm
    have hden : Fintype.card (Audit.A3800.GrSign k d) = 2 ^ (k * d) := by
      have h1 : Fintype.card (Fin k → Fin d → Bool) = (2 ^ d) ^ k := by
        simp [Fintype.card_fun]
      have h2 : Fintype.card (Audit.A3800.GrSign k d)
          = Fintype.card (Fin k → Fin d → Bool) := rfl
      rw [h2, h1, ← pow_mul, mul_comm]
    rw [Audit.A3800s7.uniformProb, hset, hden]
    simp
  constructor
  · intro h n d hn ε hε v k hk hk2
    have hA := h Real.log (Or.inl rfl) n d k v ε hn hk hε hk2
    rw [hprob] at hA
    exact hA
  · intro h logarithm hlog n d k v ε hn hk hε hbd
    have hlogn : (0 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hn)
    have hlog2 : Real.log 2 ≤ 1 := by
      have h1 : Real.log 2 ≤ (2 : ℝ) - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hbase : 24 * Real.log (n : ℝ) / ε ^ 2 ≤ (k : ℝ) := by
      rcases hlog with rfl | rfl
      · exact hbd
      · have hmono : Real.log (n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
          rw [le_div_iff₀ hlog2pos]
          have := mul_le_mul_of_nonneg_left hlog2 hlogn
          linarith
        have hε2 : (0 : ℝ) < ε ^ 2 := by positivity
        have hstep : 24 * Real.log (n : ℝ) / ε ^ 2
            ≤ 24 * (Real.log (n : ℝ) / Real.log 2) / ε ^ 2 := by
          apply div_le_div_of_nonneg_right _ hε2.le
          have := mul_le_mul_of_nonneg_left hmono (by norm_num : (0:ℝ) ≤ 24)
          linarith
        exact le_trans hstep hbd
    have hB := h n d hn ε hε v k hk hbase
    rw [hprob]
    exact hB

end Sub.S3800s7
