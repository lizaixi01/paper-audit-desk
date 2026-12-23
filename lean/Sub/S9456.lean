import Mathlib
import Audit.A8991

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9456

open Audit.A8991

theorem prove_claim_3 : claim_3 := by
  intro L Θ P _ Astar orc hsemi huniq horc ws n t α d ht hα hd hFev
  classical
  obtain ⟨hFev1, hΔpos⟩ := hFev
  set A := ucbAct orc ws t with hAdef
  set Δt := gap P Astar A with hΔdef
  set K : ℝ := (maxCard Θ : ℝ) with hKdef
  set Ln : ℝ := Real.log (n : ℝ) with hLndef
  set D : Finset (Fin L) := A \ Astar with hDdef
  set S := lowSet orc Astar ws t (α * K ^ 2 * (6 / Δt ^ 2) * Ln) with hSdef
  have hΔ : 0 < Δt := hΔpos
  have hαpos : 0 < α := by linarith
  have hsqrtα : 0 < Real.sqrt α := Real.sqrt_pos.mpr hαpos
  have hAΘ : A ∈ Θ := by
    rw [hAdef, ucbAct, ucbChoose]
    by_cases h : (ucbSt orc ws (t - 1)).unobs.Nonempty
    · rw [if_pos h]
      exact (horc.1 _).1
    · rw [if_neg h]
      exact (horc.1 _).1
  have hAcard : (A.card : ℝ) ≤ K := by
    rw [hKdef, maxCard]
    exact_mod_cast Finset.le_sup hAΘ
  have hcntge : ∀ e : Fin L, 1 ≤ ucbCnt orc ws t e := by
    have hgen : ∀ k : ℕ, ∀ e : Fin L, 1 ≤ (ucbSt orc ws k).cnt e := by
      intro k
      induction k with
      | zero =>
        intro e
        simp [ucbSt, initState]
      | succ k ih =>
        intro e
        rw [ucbSt, ucbUpdate]
        by_cases h : (ucbSt orc ws k).unobs.Nonempty
        · rw [if_pos h]
          exact ih e
        · rw [if_neg h]
          by_cases he : e ∈ ucbChoose orc (k + 1) (ucbSt orc ws k)
          · simp only [he, if_true]
            have := ih e
            omega
          · simp [he]
            exact ih e
    intro e
    rw [ucbCnt]
    exact hgen (t - 1) e
  have hconf : ∀ e : Fin L, confRad (n : ℝ) (ucbCnt orc ws t e) =
      Real.sqrt (1.5 * Ln / (ucbCnt orc ws t e : ℝ)) := fun e => rfl
  have hLn : 0 < Ln := by
    by_contra hcon
    push_neg at hcon
    have hsum0 : (∑ e ∈ D, confRad (n : ℝ) (ucbCnt orc ws t e)) = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      rw [hconf e]
      apply Real.sqrt_eq_zero'.mpr
      have hc : (0 : ℝ) < (ucbCnt orc ws t e : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hcntge e)
      have hnum : 1.5 * Ln ≤ 0 := by linarith
      exact div_nonpos_of_nonpos_of_nonneg hnum hc.le
    have hFev1' : Δt ≤ 2 * ∑ e ∈ D, confRad (n : ℝ) (ucbCnt orc ws t e) := hFev1
    rw [hsum0] at hFev1'
    linarith
  have hDne : D.Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have hFev1' : Δt ≤ 2 * ∑ e ∈ D, confRad (n : ℝ) (ucbCnt orc ws t e) := hFev1
    rw [hcon] at hFev1'
    simp at hFev1'
    linarith
  have hKpos : 0 < K := by
    by_contra hcon
    push_neg at hcon
    have hA0 : A.card = 0 := by
      have : (A.card : ℝ) ≤ 0 := le_trans hAcard hcon
      have hnn : (0 : ℝ) ≤ (A.card : ℝ) := by positivity
      have : (A.card : ℝ) = 0 := le_antisymm this hnn
      exact_mod_cast this
    obtain ⟨e, he⟩ := hDne
    rw [hDdef, Finset.mem_sdiff] at he
    rw [Finset.card_eq_zero] at hA0
    rw [hA0] at he
    simp at he
  by_cases hSd : d ≤ (S.card : ℝ)
  · left
    exact hSd
  right
  push_neg at hSd
  refine ⟨hSd, ?_⟩
  by_contra hcon
  push_neg at hcon
  -- hcon : ∀ e ∈ D, α * d^2 * (6 / Δt^2) * Ln < cnt e * (√α - 1)^2
  have hα1 : 1 < α := by
    by_contra hconα
    push_neg at hconα
    have hαeq : α = 1 := le_antisymm hconα hα
    obtain ⟨e, he⟩ := hDne
    have h := hcon e he
    rw [hαeq] at h
    simp at h
    have hpos : (0 : ℝ) < 1 * d ^ 2 * (6 / Δt ^ 2) * Ln := by positivity
    linarith
  have hsqrtα1 : 1 < Real.sqrt α := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) hα1
  have hSsub : S ⊆ D := by
    intro e he
    rw [hSdef, lowSet, Finset.mem_filter] at he
    exact he.1
  have hSmem : ∀ e ∈ S, (ucbCnt orc ws t e : ℝ) ≤ α * K ^ 2 * (6 / Δt ^ 2) * Ln := by
    intro e he
    rw [hSdef, lowSet, Finset.mem_filter] at he
    exact he.2
  -- bound for terms inside S
  have hboundS : ∀ e ∈ S, confRad (n : ℝ) (ucbCnt orc ws t e) ≤
      Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α * d) := by
    intro e he
    have heD : e ∈ D := hSsub he
    have h := hcon e heD
    have hc : (0 : ℝ) < (ucbCnt orc ws t e : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hcntge e)
    have hB : (0 : ℝ) < Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α * d) := by positivity
    rw [hconf e]
    apply le_of_lt
    rw [Real.sqrt_lt' hB]
    have hkey : 6 * α * d ^ 2 * Ln <
        Δt ^ 2 * (Real.sqrt α - 1) ^ 2 * (ucbCnt orc ws t e : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right h (sq_pos_of_pos hΔ)
      have heq : α * d ^ 2 * (6 / Δt ^ 2) * Ln * Δt ^ 2 = 6 * α * d ^ 2 * Ln := by
        field_simp
      rw [heq] at hmul
      have heq2 : (ucbCnt orc ws t e : ℝ) * (Real.sqrt α - 1) ^ 2 * Δt ^ 2 =
          Δt ^ 2 * (Real.sqrt α - 1) ^ 2 * (ucbCnt orc ws t e : ℝ) := by ring
      rw [heq2] at hmul
      exact hmul
    have hBsq : (Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α * d)) ^ 2 =
        Δt ^ 2 * (Real.sqrt α - 1) ^ 2 / (4 * α * d ^ 2) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hαpos.le]
      ring
    rw [hBsq, div_lt_iff₀ hc, div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * α * d ^ 2)]
    nlinarith [hkey]
  -- bound for terms outside S
  have hboundD : ∀ e ∈ D \ S, confRad (n : ℝ) (ucbCnt orc ws t e) ≤
      Δt / (2 * K * Real.sqrt α) := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have hcntgt : α * K ^ 2 * (6 / Δt ^ 2) * Ln < (ucbCnt orc ws t e : ℝ) := by
      by_contra hcon2
      push_neg at hcon2
      apply he.2
      rw [hSdef, lowSet, Finset.mem_filter]
      exact ⟨he.1, hcon2⟩
    have hc : (0 : ℝ) < (ucbCnt orc ws t e : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (hcntge e)
    have hB : (0 : ℝ) < Δt / (2 * K * Real.sqrt α) := by positivity
    rw [hconf e]
    apply le_of_lt
    rw [Real.sqrt_lt' hB]
    have hkey : 6 * α * K ^ 2 * Ln < Δt ^ 2 * (ucbCnt orc ws t e : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hcntgt (sq_pos_of_pos hΔ)
      have heq : α * K ^ 2 * (6 / Δt ^ 2) * Ln * Δt ^ 2 = 6 * α * K ^ 2 * Ln := by
        field_simp
      rw [heq] at hmul
      have heq2 : (ucbCnt orc ws t e : ℝ) * Δt ^ 2 =
          Δt ^ 2 * (ucbCnt orc ws t e : ℝ) := by ring
      rw [heq2] at hmul
      exact hmul
    have hBsq : (Δt / (2 * K * Real.sqrt α)) ^ 2 = Δt ^ 2 / (4 * K ^ 2 * α) := by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hαpos.le]
      ring
    rw [hBsq, div_lt_iff₀ hc, div_mul_eq_mul_div, lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * K ^ 2 * α)]
    nlinarith [hkey]
  have hsumS : (∑ e ∈ S, confRad (n : ℝ) (ucbCnt orc ws t e)) <
      Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α) := by
    have h1 : (∑ e ∈ S, confRad (n : ℝ) (ucbCnt orc ws t e)) ≤
        (S.card : ℝ) * (Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α * d)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hboundS
    have hB : (0 : ℝ) < Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α * d) := by positivity
    have h2 : (S.card : ℝ) * (Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α * d)) <
        d * (Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α * d)) :=
      mul_lt_mul_of_pos_right hSd hB
    have h3 : d * (Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α * d)) =
        Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α) := by
      field_simp
    linarith [h1, h2, h3.le]
  have hsumD : (∑ e ∈ D \ S, confRad (n : ℝ) (ucbCnt orc ws t e)) ≤
      Δt / (2 * Real.sqrt α) := by
    have h1 : (∑ e ∈ D \ S, confRad (n : ℝ) (ucbCnt orc ws t e)) ≤
        ((D \ S).card : ℝ) * (Δt / (2 * K * Real.sqrt α)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hboundD
    have hcard : ((D \ S).card : ℝ) ≤ K := by
      have hle1 : (D \ S).card ≤ A.card := by
        apply le_trans (Finset.card_le_card Finset.sdiff_subset)
        apply Finset.card_le_card
        intro e he
        rw [hDdef, Finset.mem_sdiff] at he
        exact he.1
      have hcast : ((D \ S).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hle1
      linarith [hcast, hAcard]
    have hB : (0 : ℝ) ≤ Δt / (2 * K * Real.sqrt α) := by positivity
    have h2 : ((D \ S).card : ℝ) * (Δt / (2 * K * Real.sqrt α)) ≤
        K * (Δt / (2 * K * Real.sqrt α)) :=
      mul_le_mul_of_nonneg_right hcard hB
    have h3 : K * (Δt / (2 * K * Real.sqrt α)) = Δt / (2 * Real.sqrt α) := by
      field_simp
    linarith [h1, h2, h3.le]
  have hsplit : (∑ e ∈ D, confRad (n : ℝ) (ucbCnt orc ws t e)) =
      (∑ e ∈ S, confRad (n : ℝ) (ucbCnt orc ws t e)) +
        ∑ e ∈ D \ S, confRad (n : ℝ) (ucbCnt orc ws t e) := by
    rw [← Finset.sum_sdiff hSsub]
    ring
  have hFev1' : Δt ≤ 2 * ∑ e ∈ D, confRad (n : ℝ) (ucbCnt orc ws t e) := hFev1
  have htotal : Δt * (Real.sqrt α - 1) / (2 * Real.sqrt α) + Δt / (2 * Real.sqrt α) =
      Δt / 2 := by
    field_simp
    ring
  linarith [hFev1', hsplit.le, hsumS, hsumD, htotal.le]

end Sub.S9456
