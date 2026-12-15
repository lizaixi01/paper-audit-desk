import Mathlib
import Audit.A3528
import Audit.A3528s15

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3528s15

theorem solution : Audit.A3528.claim_15 ↔ Audit.A3528s15.claim_1 := by
  have key : ∀ n r c : ℕ,
      Audit.A3528.IsFeasibleCoverParams n r c ↔
      Audit.A3528s15.feasibleCover n r c := by
    intro n r c
    constructor
    · intro h
      unfold Audit.A3528.IsFeasibleCoverParams at h
      obtain ⟨hr, hc, hlt, mρ, mσ, hsum, heq⟩ := h
      dsimp only at heq
      have hprod1 : 1 ≤ (r - 1) * c := Nat.mul_pos (by omega) hc
      have hn3 : 3 ≤ n := by omega
      have hint : ((r : ℤ) - 1) * (c : ℤ) < (n : ℤ) - 1 := by
        have hcast1 : (((r - 1) * c : ℕ) : ℤ) = ((r : ℤ) - 1) * (c : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]
          simp
        have hcast2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          simp
        have hltz : (((r - 1) * c : ℕ) : ℤ) < ((n - 1 : ℕ) : ℤ) := by
          exact_mod_cast hlt
        rw [hcast1, hcast2] at hltz
        exact hltz
      have hcle : (c : ℤ) ≤ (n : ℤ) - 2 := by
        have hc0 : (0 : ℤ) ≤ (c : ℤ) := by exact_mod_cast Nat.zero_le c
        have hr1 : (1 : ℤ) ≤ (r : ℤ) - 1 := by
          have : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
          linarith
        nlinarith
      set D : ℝ := (n : ℝ) - (r : ℝ) * (c : ℝ) - 2 with hDdef
      set S : ℝ := Real.sqrt (D ^ 2 + 4 * ((n : ℝ) - 1)) with hSdef
      have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hΔnn : 0 ≤ D ^ 2 + 4 * ((n : ℝ) - 1) := by
        nlinarith [sq_nonneg D]
      have hSsq : S ^ 2 = D ^ 2 + 4 * ((n : ℝ) - 1) := by
        rw [hSdef]
        exact Real.sq_sqrt hΔnn
      have hSgt : |D| < S := by
        have hlt2 : D ^ 2 < D ^ 2 + 4 * ((n : ℝ) - 1) := by linarith
        have hsqrtlt : Real.sqrt (D ^ 2) < Real.sqrt (D ^ 2 + 4 * ((n : ℝ) - 1)) :=
          Real.sqrt_lt_sqrt (sq_nonneg D) hlt2
        rw [Real.sqrt_sq_eq_abs] at hsqrtlt
        rw [hSdef]
        exact hsqrtlt
      have habs := abs_lt.mp hSgt
      have hρpos : 0 < (D + S) / 2 := by linarith
      have hσneg : (D - S) / 2 < 0 := by linarith
      have hsumpos : 0 < mρ + mσ := by
        rw [hsum]
        exact Nat.mul_pos (by omega) (by omega)
      have hmρpos : 0 < mρ := by
        by_contra hnot
        have hm0 : mρ = 0 := by omega
        subst hm0
        simp only [Nat.cast_zero, zero_mul, zero_add] at heq
        have hmσ0 : mσ = 0 := by
          have hcases := mul_eq_zero.mp heq
          have hσne : (D - S) / 2 ≠ 0 := ne_of_lt hσneg
          have hcast0 : (mσ : ℝ) = 0 := hcases.resolve_right hσne
          exact_mod_cast hcast0
        omega
      have hmσpos : 0 < mσ := by
        by_contra hnot
        have hm0 : mσ = 0 := by omega
        subst hm0
        simp only [Nat.cast_zero, zero_mul, add_zero] at heq
        have hmρ0 : mρ = 0 := by
          have hcases := mul_eq_zero.mp heq
          have hρne : (D + S) / 2 ≠ 0 := ne_of_gt hρpos
          have hcast0 : (mρ : ℝ) = 0 := hcases.resolve_right hρne
          exact_mod_cast hcast0
        omega
      refine ⟨by omega, hr, hc, hint, hcle,
        (D + S) / 2, (D - S) / 2, mρ, mσ, hmρpos, hmσpos, hσneg, hρpos, ?_, ?_, ?_, ?_⟩
      · rw [← hDdef]
        ring
      · have htmp : ((D + S) / 2) * ((D - S) / 2) = (D ^ 2 - S ^ 2) / 4 := by ring
        rw [htmp, hSsq]
        ring
      · rw [hsum]
        exact Nat.mul_comm _ _
      · exact heq
    · intro h
      unfold Audit.A3528s15.feasibleCover at h
      obtain ⟨hn, hr, hc, hint, hcle, ρ, σ, m₁, m₂, hm₁, hm₂, hσneg, hρpos,
        hsumreal, hprod, hmsum, hweq⟩ := h
      have hn3 : 3 ≤ n := by
        have hcast1 : (((r - 1) * c : ℕ) : ℤ) = ((r : ℤ) - 1) * (c : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]
          simp
        have hcast2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          simp
        have hprodpos : (0 : ℤ) < ((r : ℤ) - 1) * (c : ℤ) := by
          have hr1 : (0 : ℤ) < (r : ℤ) - 1 := by
            have : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
            linarith
          have hc0 : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc
          exact mul_pos hr1 hc0
        omega
      have hlt : (r - 1) * c < n - 1 := by
        have hcast1 : (((r - 1) * c : ℕ) : ℤ) = ((r : ℤ) - 1) * (c : ℤ) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ r)]
          simp
        have hcast2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]
          simp
        have hltz : (((r - 1) * c : ℕ) : ℤ) < ((n - 1 : ℕ) : ℤ) := by
          rw [hcast1, hcast2]
          exact hint
        exact_mod_cast hltz
      set D : ℝ := (n : ℝ) - (r : ℝ) * (c : ℝ) - 2 with hDdef
      set S : ℝ := Real.sqrt (D ^ 2 + 4 * ((n : ℝ) - 1)) with hSdef
      have hnreal : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hΔnn : 0 ≤ D ^ 2 + 4 * ((n : ℝ) - 1) := by
        nlinarith [sq_nonneg D]
      have hSsq : S ^ 2 = D ^ 2 + 4 * ((n : ℝ) - 1) := by
        rw [hSdef]
        exact Real.sq_sqrt hΔnn
      have hdiffsq : (ρ - σ) ^ 2 = D ^ 2 + 4 * ((n : ℝ) - 1) := by
        have h1 : (ρ - σ) ^ 2 = (ρ + σ) ^ 2 - 4 * (ρ * σ) := by ring
        rw [h1, hsumreal, hprod]
        ring
      have hdiff : ρ - σ = S := by
        have hnonneg : 0 ≤ ρ - σ := by linarith
        have hsqrt : Real.sqrt ((ρ - σ) ^ 2) = ρ - σ := Real.sqrt_sq hnonneg
        rw [hdiffsq, ← hSdef] at hsqrt
        exact hsqrt.symm
      have hρeq : ρ = (D + S) / 2 := by linarith
      have hσeq : σ = (D - S) / 2 := by linarith
      refine ⟨hr, hc, hlt, m₁, m₂, ?_, ?_⟩
      · rw [hmsum]
        exact Nat.mul_comm _ _
      · dsimp only
        rw [← hDdef, ← hSdef, ← hρeq, ← hσeq]
        exact hweq
  constructor
  · intro h r δ hδ1 hδ2 hδ3
    have hset : {p : ℕ × ℕ |
        ((p.1 : ℤ) - (r : ℤ) * (p.2 : ℤ) - 2 = δ) ∧
        Audit.A3528.IsFeasibleCoverParams p.1 r p.2} =
        {p : ℕ × ℕ | Audit.A3528s15.feasibleCover p.1 r p.2 ∧
        ((p.1 : ℤ) - (r : ℤ) * (p.2 : ℤ) - 2 = δ)} := by
      ext p
      simp only [Set.mem_setOf_eq]
      exact ⟨fun hp => ⟨(key p.1 r p.2).mp hp.2, hp.1⟩,
        fun hp => ⟨hp.2, (key p.1 r p.2).mpr hp.1⟩⟩
    have hfin := h r δ hδ1 hδ2 hδ3
    rw [hset] at hfin
    exact hfin
  · intro h r δ hδ1 hδ2 hδ3
    have hset : {p : ℕ × ℕ | Audit.A3528s15.feasibleCover p.1 r p.2 ∧
        ((p.1 : ℤ) - (r : ℤ) * (p.2 : ℤ) - 2 = δ)} =
        {p : ℕ × ℕ |
        ((p.1 : ℤ) - (r : ℤ) * (p.2 : ℤ) - 2 = δ) ∧
        Audit.A3528.IsFeasibleCoverParams p.1 r p.2} := by
      ext p
      simp only [Set.mem_setOf_eq]
      exact ⟨fun hp => ⟨hp.2, (key p.1 r p.2).mpr hp.1⟩,
        fun hp => ⟨(key p.1 r p.2).mp hp.2, hp.1⟩⟩
    have hfin := h r δ hδ1 hδ2 hδ3
    rw [hset] at hfin
    exact hfin

end Sub.S3528s15
