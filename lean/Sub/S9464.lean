import Mathlib
import Audit.A9083

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9464

open Audit.A9083

theorem refute_claim_10 : ¬ claim_10 := by
  intro h
  let F : Set (Fin 1 → ℝ) := Set.Icc (-1) 0
  let f : ℕ → (Fin 1 → ℝ) → ℝ := fun t y => if t = 1 then y 0 else 0
  let gf : ℕ → (Fin 1 → ℝ) → Fin 1 → ℝ :=
    fun t _ => if t = 1 then fun _ => 1 else 0
  let x : ℕ → Fin 1 → ℝ := fun t => if t ≤ 1 then 0 else fun _ => -1
  let g : ℕ → Fin 1 → ℝ := fun t => if t = 1 then fun _ => 1 else 0
  let v : ℕ → Fin 1 → ℝ :=
    fun t => if t = 0 then 0 else fun _ => (24 / 25 : ℝ) ^ (t - 1)
  let b2 : ℕ → ℝ := fun t => if t = 1 then 0 else 24 / 25
  have hxF : ∀ t, x t ∈ F := by
    intro t
    by_cases ht : t ≤ 1 <;> simp [x, F, ht, Pi.le_def]
  have hprob : IsFiniteOnlineConvexProblem 25 F 1 1 f gf := by
    refine ⟨by norm_num, by norm_num, ⟨0, by simp [F, Pi.le_def]⟩,
      isClosed_Icc, convex_Icc (-1) 0, ⟨by norm_num, ?_⟩, by norm_num, ?_, ?_, ?_⟩
    · intro a ha b hb i
      have hai : a i ∈ Set.Icc (-1 : ℝ) 0 := ⟨ha.1 i, ha.2 i⟩
      have hbi : b i ∈ Set.Icc (-1 : ℝ) 0 := ⟨hb.1 i, hb.2 i⟩
      rw [abs_le]
      constructor <;> linarith [hai.1, hai.2, hbi.1, hbi.2]
    · intro t _ _
      refine ⟨convex_Icc (-1) 0, ?_⟩
      intro a _ b _ p q hp hq hpq
      by_cases ht : t = 1 <;> simp [f, ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpq]
    · intro t _ _ y _
      by_cases ht : t = 1
      · subst ht
        have hgrad : gradCLM (gf 1 y) = ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 1 => ℝ) 0 := by
          ext z
          simp [gradCLM, gf, Fin.sum_univ_one]
        rw [HasGradAt, hgrad]
        have hf : f 1 = ⇑(ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin 1 => ℝ) 0) := by
          funext z
          simp [f]
        rw [hf]
        exact ContinuousLinearMap.hasFDerivAt _
      · have hgrad : gradCLM (gf t y) = 0 := by
          ext z
          simp [gradCLM, gf, ht]
        rw [HasGradAt, hgrad]
        have hf : f t = fun _ => 0 := by
          funext z
          simp [f, ht]
        rw [hf]
        simpa using hasFDerivAt_const (0 : ℝ) y
    · intro t _ _ y _ i
      by_cases ht : t = 1 <;> simp [gf, ht]
  have hrun : IsAdamNCRun 25 F gf 1 (fun _ => 0) b2 x g g v := by
    refine ⟨hxF 1, by simp [g], by simp [v], ?_⟩
    intro t ht
    have hproj : IsWeightedProj F (fun i => Real.sqrt (v (t + 1) i))
        (fun i => x (t + 1) i -
          (1 / Real.sqrt ((t + 1 : ℕ) : ℝ)) * g (t + 1) i /
            Real.sqrt (v (t + 1) i)) (x (t + 2)) := by
      have hEq : (fun i => x (t + 1) i -
            (1 / Real.sqrt ((t + 1 : ℕ) : ℝ)) * g (t + 1) i /
              Real.sqrt (v (t + 1) i)) = x (t + 2) := by
        funext i
        by_cases ht0 : t = 0
        · subst ht0
          simp [x, g, v]
        · have h1 : ¬ t + 1 ≤ 1 := by omega
          have h2 : ¬ t + 2 ≤ 1 := by omega
          have h3 : t + 1 ≠ 1 := by omega
          have hg : g (t + 1) = 0 := by
            show (if t + 1 = 1 then (fun _ : Fin 1 => (1 : ℝ)) else 0) = 0
            rw [if_neg h3]
          simp [x, h1, h2, hg]
      refine ⟨hxF (t + 2), ?_⟩
      intro y _
      rw [hEq]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, Finset.sum_const_zero]
      apply Finset.sum_nonneg
      intro i _
      positivity
    refine ⟨rfl, ?_, ?_, ?_, hproj⟩
    · intro i
      simp [g]
    · intro i
      by_cases ht0 : t = 0
      · subst ht0
        simp [v, b2, g]
      · have h1 : t + 1 ≠ 1 := by omega
        have h2 : t + 1 ≠ 0 := by omega
        have h3 : t ≠ 0 := ht0
        have hpow : (24 / 25 : ℝ) ^ t =
            (24 / 25) * (24 / 25 : ℝ) ^ (t - 1) := by
          conv_lhs => rw [show t = (t - 1) + 1 by omega]
          rw [pow_succ]
          ring
        simp [v, b2, g, h1, h2, h3, hpow]
    · intro i
      have h2 : t + 1 ≠ 0 := by omega
      simp [v, h2, pow_pos]
  have hzeta : ∀ t : ℕ, 1 ≤ t → t ≤ 25 → ∀ i : Fin 1,
      (1 / (1 / Real.sqrt (25 : ℝ))) *
          Real.sqrt (∑ j ∈ Finset.Icc 1 t,
            (∏ l ∈ Finset.Icc (j + 1) t, b2 l) * (1 - b2 j) * (g j i) ^ 2) ≥
        (1 / (1 / 3 : ℝ)) * Real.sqrt (∑ j ∈ Finset.Icc 1 t, (g j i) ^ 2) := by
    intro t ht1 ht25 i
    have hsum1 : (∑ j ∈ Finset.Icc 1 t,
          (∏ l ∈ Finset.Icc (j + 1) t, b2 l) * (1 - b2 j) * (g j i) ^ 2) =
        (24 / 25 : ℝ) ^ (t - 1) := by
      rw [Finset.sum_eq_single 1]
      · have hprod : (∏ l ∈ Finset.Icc (1 + 1) t, b2 l) =
            (24 / 25 : ℝ) ^ (t - 1) := by
          rw [Finset.prod_eq_pow_card]
          · congr 1
            simp [Nat.card_Icc]
          · intro l hl
            have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
            simp [b2, show l ≠ 1 by omega]
        simp [hprod, b2, g]
      · intro j hj hj1
        simp [g, hj1]
      · simp [ht1]
    have hsum2 : (∑ j ∈ Finset.Icc 1 t, (g j i) ^ 2) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp [g]
      · intro j _ hj1
        simp [g, hj1]
      · simp [ht1]
    rw [hsum1, hsum2]
    have hpow : (9 / 25 : ℝ) ≤ (24 / 25 : ℝ) ^ (t - 1) := by
      have hle : (24 / 25 : ℝ) ^ 24 ≤ (24 / 25 : ℝ) ^ (t - 1) := by
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
        omega
      have hnum : (9 / 25 : ℝ) ≤ (24 / 25 : ℝ) ^ 24 := by norm_num
      linarith
    have hsqrt : (3 / 5 : ℝ) ≤ Real.sqrt ((24 / 25 : ℝ) ^ (t - 1)) := by
      have h := Real.sqrt_le_sqrt hpow
      have h95 : Real.sqrt (9 / 25 : ℝ) = 3 / 5 := by
        rw [show (9 / 25 : ℝ) = (3 / 5) ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)
      rwa [h95] at h
    have h25 : Real.sqrt (25 : ℝ) = 5 := by
      rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [h25]
    simp [Real.sqrt_one]
    linarith
  have hmono : ∀ t : ℕ, 1 ≤ t → t < 25 → ∀ i : Fin 1,
      Real.sqrt (v (t + 1) i) / (1 / Real.sqrt ((t + 1 : ℕ) : ℝ)) ≥
        Real.sqrt (v t i) / (1 / Real.sqrt (t : ℝ)) := by
    intro t ht1 ht25 i
    have hv1 : v (t + 1) i = (24 / 25 : ℝ) ^ t := by
      simp [v]
    have hv2 : v t i = (24 / 25 : ℝ) ^ (t - 1) := by
      simp [v, show t ≠ 0 by omega]
    rw [hv1, hv2]
    simp only [one_div, div_inv_eq_mul, inv_inv]
    rw [
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hfactor : (24 / 25 : ℝ) ^ t * ((t : ℝ) + 1) =
        (24 / 25 : ℝ) ^ (t - 1) * ((24 / 25) * ((t : ℝ) + 1)) := by
      have hpow : (24 / 25 : ℝ) ^ t = (24 / 25) * (24 / 25 : ℝ) ^ (t - 1) := by
        conv_lhs => rw [show t = (t - 1) + 1 by omega]
        rw [pow_succ]
        ring
      rw [hpow]
      ring
    have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by norm_num
    rw [hcast, hfactor]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ht24 : (t : ℝ) ≤ 24 := by
      have : t ≤ 24 := by omega
      exact_mod_cast this
    linarith
  have hle := h 1 25 F 1 1 1 0 (1 / 3) (fun _ => 0) b2 f gf x g g v
    hprob (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rfl (fun t _ _ => ⟨le_rfl, le_rfl⟩)
    (fun t _ _ => by
      by_cases ht : t = 1 <;> simp [b2, ht] <;> norm_num)
    hrun hzeta hmono
  have hLHS : (∑ t ∈ Finset.Icc (1 : ℕ) 25,
        (1 / Real.sqrt (t : ℝ)) * (∑ i : Fin 1, (g t i) ^ 2 / Real.sqrt (v t i))) = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp [g, v, Fin.sum_univ_one]
    · intro t _ ht1
      simp [g, ht1]
    · simp
  have hRHS : (2 * (1 / 3 : ℝ) / (1 - 0) ^ 2) *
        (∑ i : Fin 1, gradCoordNorm g 25 i) = 2 / 3 := by
    have hnorm : ∀ i : Fin 1, gradCoordNorm g 25 i = 1 := by
      intro i
      unfold gradCoordNorm
      rw [Finset.sum_eq_single 1]
      · simp [g]
      · intro t _ ht1
        simp [g, ht1]
      · simp
    simp [Fin.sum_univ_one, hnorm]
    norm_num
  rw [hLHS, hRHS] at hle
  norm_num at hle

end Sub.S9464
