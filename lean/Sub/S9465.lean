import Mathlib
import Audit.A9083

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9465

open Audit.A9083

lemma quad_ineq_aux (β₁ β₂ β a b : ℝ) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 < β₂) (hβ₂1 : β₂ < 1) (hβ0 : 0 ≤ β) (hβle : β ≤ β₁)
    (hγ : β₁ / Real.sqrt β₂ < 1) :
    (β * a + (1 - β) * b) ^ 2 ≤
      (β₁ / Real.sqrt β₂) * a ^ 2 + (1 / (1 - β₁ * Real.sqrt β₂)) * b ^ 2 := by
  by_cases hβ₁z : β₁ = 0
  · have hβz : β = 0 := le_antisymm (hβ₁z ▸ hβle) hβ0
    simp [hβ₁z, hβz]
  · have hβ₁pos : 0 < β₁ := lt_of_le_of_ne hβ₁0 (Ne.symm hβ₁z)
    set s := Real.sqrt β₂ with hs_def
    have hspos : 0 < s := Real.sqrt_pos.mpr hβ₂0
    have hs1 : s < 1 := by
      have h := Real.sqrt_lt_sqrt hβ₂0.le hβ₂1
      rwa [Real.sqrt_one] at h
    have hs_le : s ≤ 1 := hs1.le
    have hprod : β₁ * s < 1 := by
      calc β₁ * s ≤ β₁ * 1 := by
            apply mul_le_mul_of_nonneg_left hs_le hβ₁0
        _ = β₁ := mul_one _
        _ < 1 := hβ₁1
    set γ := β₁ / s with hγ_def
    have hγpos : 0 < γ := div_pos hβ₁pos hspos
    have hβγ : β ^ 2 < γ := by
      rw [hγ_def, lt_div_iff₀ hspos]
      have h1 : β ^ 2 * s ≤ β₁ ^ 2 * s := by
        apply mul_le_mul_of_nonneg_right _ hspos.le
        apply pow_le_pow_left₀ hβ0 hβle
      have h2 : β₁ ^ 2 * s < β₁ := by
        have : β₁ ^ 2 * s = β₁ * (β₁ * s) := by ring
        rw [this]
        calc β₁ * (β₁ * s) < β₁ * 1 :=
              mul_lt_mul_of_pos_left hprod hβ₁pos
          _ = β₁ := mul_one _
      linarith
    set D := γ - β ^ 2 with hD_def
    have hDpos : 0 < D := sub_pos.mpr hβγ
    have hcoeff : (1 - β) ^ 2 * γ / D ≤ 1 / (1 - β₁ * s) := by
      have hγD : γ / D ≤ 1 / (1 - β₁ * s) := by
        have hden : γ - β₁ ^ 2 ≤ D := by
          rw [hD_def]
          have : β ^ 2 ≤ β₁ ^ 2 := pow_le_pow_left₀ hβ0 hβle 2
          linarith
        have hdenpos : 0 < γ - β₁ ^ 2 := by
          rw [hγ_def, sub_pos, lt_div_iff₀ hspos]
          have : β₁ ^ 2 * s = β₁ * (β₁ * s) := by ring
          rw [this]
          calc β₁ * (β₁ * s) < β₁ * 1 :=
                mul_lt_mul_of_pos_left hprod hβ₁pos
            _ = β₁ := mul_one _
        have heq : γ / (γ - β₁ ^ 2) = 1 / (1 - β₁ * s) := by
          have hγs : γ * s = β₁ := by
            rw [hγ_def]
            field_simp
          have hfact : γ - β₁ ^ 2 = γ * (1 - β₁ * s) := by
            have : γ * (β₁ * s) = β₁ ^ 2 := by
              calc γ * (β₁ * s) = β₁ * (γ * s) := by ring
                _ = β₁ * β₁ := by rw [hγs]
                _ = β₁ ^ 2 := by ring
            linarith [this]
          rw [hfact]
          field_simp
        calc γ / D ≤ γ / (γ - β₁ ^ 2) := by
              apply div_le_div_of_nonneg_left hγpos.le hdenpos hden
          _ = 1 / (1 - β₁ * s) := heq
      have h1β : (1 - β) ^ 2 ≤ 1 := by
        have hle : 1 - β ≤ 1 := by linarith
        have hnn : 0 ≤ 1 - β := by linarith [hβle, hβ₁1]
        nlinarith [sq_nonneg (1 - β)]
      calc (1 - β) ^ 2 * γ / D = (1 - β) ^ 2 * (γ / D) := by ring
        _ ≤ 1 * (1 / (1 - β₁ * s)) := by
            apply mul_le_mul h1β hγD (by positivity) (by norm_num)
        _ = 1 / (1 - β₁ * s) := one_mul _
    have hid : γ * a ^ 2 + (1 / (1 - β₁ * s)) * b ^ 2 -
        (β * a + (1 - β) * b) ^ 2 =
        D * (a - β * (1 - β) / D * b) ^ 2 +
          ((1 / (1 - β₁ * s)) - (1 - β) ^ 2 * γ / D) * b ^ 2 := by
      rw [hD_def]
      field_simp
      ring
    have hnn1 : 0 ≤ D * (a - β * (1 - β) / D * b) ^ 2 :=
      mul_nonneg hDpos.le (sq_nonneg _)
    have hnn2 : 0 ≤ ((1 / (1 - β₁ * s)) - (1 - β) ^ 2 * γ / D) * b ^ 2 :=
      mul_nonneg (sub_nonneg.mpr hcoeff) (sq_nonneg _)
    linarith [hid, hnn1, hnn2]

lemma harmonic_aux (T : ℕ) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t) ≤ 1 + Real.log T := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hstep : (1 : ℝ) / (n + 1) ≤ Real.log (n + 1) - Real.log n := by
      have hx : (0 : ℝ) < n / (n + 1) := by positivity
      have hlog := Real.log_le_sub_one_of_pos hx
      have hdiv : Real.log (n / (n + 1)) = Real.log n - Real.log (n + 1) := by
        rw [Real.log_div (ne_of_gt hnR) (by positivity)]
      have hfrac : (n : ℝ) / (n + 1) - 1 = -(1 / (n + 1)) := by
        field_simp
        ring
      rw [hdiv, hfrac] at hlog
      push_cast
      linarith
    push_cast
    push_cast at hstep
    linarith [ih, hstep]

theorem prove_claim_9 : claim_9 := by
  intro d T F D_inf G_inf α β₁ β₂ β₁_seq f grad_f x g m v v_hat
    hprob hα hβ₁0 hβ₁1 hβ₂0 hβ₂1 hβseq1 hβseq hγlt hrun
  obtain ⟨-, hT, -⟩ := hprob
  obtain ⟨-, hm0, hv0, hvhat0, hstep⟩ := hrun
  dsimp only
  set s := Real.sqrt β₂ with hs_def
  have hspos : 0 < s := Real.sqrt_pos.mpr hβ₂0
  have hs1 : s < 1 := by
    have h := Real.sqrt_lt_sqrt hβ₂0.le hβ₂1
    rwa [Real.sqrt_one] at h
  set γ := β₁ / s with hγ_def
  have hγ0 : 0 ≤ γ := div_nonneg hβ₁0 hspos.le
  have hγ1 : γ < 1 := hγlt
  set C0 := 1 / (1 - β₁ * s) with hC0_def
  have hprod : β₁ * s < 1 := by
    calc β₁ * s ≤ β₁ * 1 :=
          mul_le_mul_of_nonneg_left hs1.le hβ₁0
      _ = β₁ := mul_one _
      _ < 1 := hβ₁1
  have hC0pos : 0 < C0 := by
    rw [hC0_def]
    positivity
  have hv_nonneg : ∀ t : ℕ, t ≤ T → ∀ i : Fin d, 0 ≤ v t i := by
    intro t
    induction t with
    | zero =>
      intro _ i
      rw [hv0]
      simp
    | succ k ih =>
      intro hk i
      have hkT : k < T := hk
      have hveq := (hstep k hkT).2.2.1 i
      rw [hveq]
      have h1 := ih (by omega) i
      positivity
  have hvhat_pos : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d, 0 < v_hat t i := by
    intro t ht1 htT i
    have h := (hstep (t - 1) (by omega)).2.2.2.2.1 i
    rwa [Nat.sub_add_cancel ht1] at h
  have hvhat_ge_v : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d, v t i ≤ v_hat t i := by
    intro t ht1 htT i
    have h := (hstep (t - 1) (by omega)).2.2.2.1 i
    rw [Nat.sub_add_cancel ht1] at h
    rw [h]
    exact le_max_right _ _
  have hvhat_mono : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
      v_hat (t - 1) i ≤ v_hat t i := by
    intro t ht1 htT i
    have h := (hstep (t - 1) (by omega)).2.2.2.1 i
    rw [Nat.sub_add_cancel ht1] at h
    rw [h]
    exact le_max_left _ _
  have hg_le_vhat : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
      (1 - β₂) * (g t i) ^ 2 ≤ v_hat t i := by
    intro t ht1 htT i
    have hveq := (hstep (t - 1) (by omega)).2.2.1 i
    rw [Nat.sub_add_cancel ht1] at hveq
    have hprev := hv_nonneg (t - 1) (by omega) i
    have h1 : (1 - β₂) * (g t i) ^ 2 ≤ v t i := by
      rw [hveq]
      have : 0 ≤ β₂ * v (t - 1) i := mul_nonneg hβ₂0.le hprev
      linarith
    exact le_trans h1 (hvhat_ge_v t ht1 htT i)
  have hm_eq : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
      m t i = β₁_seq t * m (t - 1) i + (1 - β₁_seq t) * g t i := by
    intro t ht1 htT i
    have h := (hstep (t - 1) (by omega)).2.1 i
    rwa [Nat.sub_add_cancel ht1] at h
  -- per-coordinate bound
  have hcoord : ∀ i : Fin d,
      (∑ t ∈ Finset.Icc 1 T, (α / Real.sqrt (t : ℝ)) *
        ((m t i) ^ 2 / Real.sqrt (v_hat t i))) ≤
      (α * Real.sqrt (1 + Real.log (T : ℝ))) /
        ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) * gradCoordNorm g T i := by
    intro i
    set w : ℕ → ℝ := fun t => α / (Real.sqrt (t : ℝ) * Real.sqrt (v_hat t i)) with hw_def
    have hw_pos : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 < w t := by
      intro t ht1 htT
      rw [hw_def]
      dsimp only
      apply div_pos hα
      apply mul_pos
      · apply Real.sqrt_pos.mpr
        exact_mod_cast ht1
      · exact Real.sqrt_pos.mpr (hvhat_pos t ht1 htT i)
    have hw_mono : ∀ t : ℕ, 2 ≤ t → t ≤ T → w t ≤ w (t - 1) := by
      intro t ht2 htT
      rw [hw_def]
      dsimp only
      apply div_le_div_of_nonneg_left hα.le
      · apply mul_pos
        · apply Real.sqrt_pos.mpr
          have h : 0 < t - 1 := by omega
          exact_mod_cast h
        · exact Real.sqrt_pos.mpr (hvhat_pos (t - 1) (by omega) (by omega) i)
      · apply mul_le_mul
        · apply Real.sqrt_le_sqrt
          have h : t - 1 ≤ t := by omega
          exact_mod_cast h
        · apply Real.sqrt_le_sqrt
          exact hvhat_mono t (by omega) htT i
        · exact Real.sqrt_nonneg _
        · exact Real.sqrt_nonneg _
    set S : ℕ → ℝ := fun T' =>
      ∑ t ∈ Finset.Icc 1 T', w t * (m t i) ^ 2 with hS_def
    set G : ℕ → ℝ := fun T' =>
      ∑ t ∈ Finset.Icc 1 T', w t * (g t i) ^ 2 with hG_def
    have hquad : ∀ t : ℕ, 1 ≤ t → t ≤ T →
        w t * (m t i) ^ 2 ≤ γ * (w t * (m (t - 1) i) ^ 2) +
          C0 * (w t * (g t i) ^ 2) := by
      intro t ht1 htT
      have hβ := hβseq t ht1 htT
      have hq := quad_ineq_aux β₁ β₂ (β₁_seq t) (m (t - 1) i) (g t i)
        hβ₁0 hβ₁1 hβ₂0 hβ₂1 hβ.1 hβ.2 hγlt
      rw [hm_eq t ht1 htT i]
      have hw := (hw_pos t ht1 htT).le
      have h := mul_le_mul_of_nonneg_left hq hw
      calc w t * (β₁_seq t * m (t - 1) i + (1 - β₁_seq t) * g t i) ^ 2
          ≤ w t * (γ * (m (t - 1) i) ^ 2 + C0 * (g t i) ^ 2) := h
        _ = γ * (w t * (m (t - 1) i) ^ 2) + C0 * (w t * (g t i) ^ 2) := by ring
    have htele : ∀ T' : ℕ, 1 ≤ T' → T' ≤ T →
        S T' - γ * S (T' - 1) ≤ C0 * G T' := by
      intro T' hT'
      induction T', hT' using Nat.le_induction with
      | base =>
        intro h1T
        have hS1 : S 1 = w 1 * (m 1 i) ^ 2 := by
          rw [hS_def]
          dsimp only
          simp
        have hS0 : S (1 - 1) = 0 := by
          rw [hS_def]
          dsimp only
          simp
        have hG1 : G 1 = w 1 * (g 1 i) ^ 2 := by
          rw [hG_def]
          dsimp only
          simp
        rw [hS1, hS0, hG1]
        have hq := hquad 1 le_rfl h1T
        have hm0i : m (1 - 1) i = 0 := by
          have : m 0 = 0 := hm0
          simp [this]
        rw [hm0i] at hq
        simp at hq ⊢
        linarith [hq]
      | succ n hn ih =>
        intro hnT
        have ih' := ih (by omega)
        have hSn : S (n + 1) = S n + w (n + 1) * (m (n + 1) i) ^ 2 := by
          rw [hS_def]
          dsimp only
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hGn : G (n + 1) = G n + w (n + 1) * (g (n + 1) i) ^ 2 := by
          rw [hG_def]
          dsimp only
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
        have hSprev : S n = S (n - 1) + w n * (m n i) ^ 2 := by
          conv_lhs => rw [show n = (n - 1) + 1 by omega]
          rw [hS_def]
          dsimp only
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1)]
          rw [show n - 1 + 1 = n by omega]
        have hq := hquad (n + 1) (by omega) hnT
        have hwm : w (n + 1) ≤ w n := by
          have h := hw_mono (n + 1) (by omega) hnT
          rwa [show n + 1 - 1 = n by omega] at h
        have hmn : m ((n + 1) - 1) i = m n i := by
          rw [show n + 1 - 1 = n by omega]
        rw [hmn] at hq
        have hγw : γ * (w (n + 1) * (m n i) ^ 2) ≤
            γ * (w n * (m n i) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hγ0
          exact mul_le_mul_of_nonneg_right hwm (sq_nonneg _)
        have hγS : γ * S n = γ * S (n - 1) + γ * (w n * (m n i) ^ 2) := by
          rw [hSprev]
          ring
        rw [hSn, hGn, show n + 1 - 1 = n by omega, mul_add]
        linarith [ih', hq, hγw, hγS]
    have hST : (1 - γ) * S T ≤ C0 * G T := by
      have h := htele T hT le_rfl
      have hSmono : S (T - 1) ≤ S T := by
        by_cases hT1 : T = 1
        · rw [hT1]
          have hS0 : S (1 - 1) = 0 := by
            rw [hS_def]
            dsimp only
            simp
          rw [hS0]
          rw [hS_def]
          dsimp only
          apply Finset.sum_nonneg
          intro t ht
          rw [Finset.mem_Icc] at ht
          have htT : t ≤ T := by
            have ht2 := ht.2
            omega
          exact mul_nonneg (hw_pos t ht.1 htT).le (sq_nonneg _)
        · have hSeq : S T = S (T - 1) + w T * (m T i) ^ 2 := by
            conv_lhs => rw [show T = (T - 1) + 1 by omega]
            rw [hS_def]
            dsimp only
            rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ T - 1 + 1)]
            rw [show T - 1 + 1 = T by omega]
          rw [hSeq]
          have : 0 ≤ w T * (m T i) ^ 2 :=
            mul_nonneg (hw_pos T hT le_rfl).le (sq_nonneg _)
          linarith
      have : γ * S (T - 1) ≤ γ * S T :=
        mul_le_mul_of_nonneg_left hSmono hγ0
      linarith [h, this]
    -- bound G T
    have hGbound : G T ≤ (α / Real.sqrt (1 - β₂)) *
        ∑ t ∈ Finset.Icc 1 T, |g t i| / Real.sqrt (t : ℝ) := by
      rw [hG_def]
      dsimp only
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro t ht
      rw [Finset.mem_Icc] at ht
      have ht1 := ht.1
      have htT := ht.2
      have hsqrt_t : 0 < Real.sqrt (t : ℝ) := by
        apply Real.sqrt_pos.mpr
        exact_mod_cast ht1
      have hsqrt_v : 0 < Real.sqrt (v_hat t i) :=
        Real.sqrt_pos.mpr (hvhat_pos t ht1 htT i)
      have hsqrt_1β : 0 < Real.sqrt (1 - β₂) :=
        Real.sqrt_pos.mpr (by linarith)
      have hkey : (g t i) ^ 2 / Real.sqrt (v_hat t i) ≤
          |g t i| / Real.sqrt (1 - β₂) := by
        rw [div_le_div_iff₀ hsqrt_v hsqrt_1β]
        have hle : Real.sqrt (1 - β₂) * |g t i| ≤ Real.sqrt (v_hat t i) := by
          have h1 : Real.sqrt ((1 - β₂) * (g t i) ^ 2) ≤
              Real.sqrt (v_hat t i) :=
            Real.sqrt_le_sqrt (hg_le_vhat t ht1 htT i)
          have h2 : Real.sqrt ((1 - β₂) * (g t i) ^ 2) =
              Real.sqrt (1 - β₂) * |g t i| := by
            rw [Real.sqrt_mul (by linarith), Real.sqrt_sq_eq_abs]
          rwa [h2] at h1
        calc (g t i) ^ 2 * Real.sqrt (1 - β₂)
            = |g t i| * (Real.sqrt (1 - β₂) * |g t i|) := by
              rw [← sq_abs]
              ring
          _ ≤ |g t i| * Real.sqrt (v_hat t i) :=
              mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      rw [hw_def]
      dsimp only
      have heq1 : α / (Real.sqrt (t : ℝ) * Real.sqrt (v_hat t i)) * (g t i) ^ 2 =
          (α / Real.sqrt (t : ℝ)) * ((g t i) ^ 2 / Real.sqrt (v_hat t i)) := by
        field_simp
      have heq2 : α / Real.sqrt (1 - β₂) * (|g t i| / Real.sqrt (t : ℝ)) =
          (α / Real.sqrt (t : ℝ)) * (|g t i| / Real.sqrt (1 - β₂)) := by
        field_simp
      rw [heq1, heq2]
      apply mul_le_mul_of_nonneg_left hkey
      positivity
    -- Cauchy-Schwarz
    have hcauchy : (∑ t ∈ Finset.Icc 1 T, |g t i| / Real.sqrt (t : ℝ)) ≤
        Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T)
        (fun t => 1 / Real.sqrt (t : ℝ)) (fun t => |g t i|)
      have hterm : ∀ t ∈ Finset.Icc 1 T,
          (1 / Real.sqrt (t : ℝ)) * |g t i| = |g t i| / Real.sqrt (t : ℝ) := by
        intro t _
        rw [one_div, inv_mul_eq_div]
      rw [Finset.sum_congr rfl hterm] at hcs
      have ha : (∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) ^ 2) =
          ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / t := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_Icc] at ht
        have htR : (0 : ℝ) < t := by exact_mod_cast ht.1
        rw [div_pow, one_pow, Real.sq_sqrt htR.le]
      have hb : (∑ t ∈ Finset.Icc 1 T, |g t i| ^ 2) =
          ∑ t ∈ Finset.Icc 1 T, (g t i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [sq_abs]
      rw [ha, hb] at hcs
      have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.Icc 1 T,
          |g t i| / Real.sqrt (t : ℝ) := by
        apply Finset.sum_nonneg
        intro t _
        positivity
      have hlog_nonneg : 0 ≤ Real.log (T : ℝ) := by
        apply Real.log_nonneg
        exact_mod_cast hT
      have hnorm_nonneg : 0 ≤ gradCoordNorm g T i := by
        rw [gradCoordNorm]
        exact Real.sqrt_nonneg _
      have hsq : (∑ t ∈ Finset.Icc 1 T, |g t i| / Real.sqrt (t : ℝ)) ^ 2 ≤
          (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by linarith), gradCoordNorm,
          Real.sq_sqrt (by
            apply Finset.sum_nonneg
            intro t _
            positivity)]
        exact le_trans hcs (by
          apply mul_le_mul_of_nonneg_right (harmonic_aux T hT)
          apply Finset.sum_nonneg
          intro t _
          positivity)
      have hprod_nonneg : 0 ≤ Real.sqrt (1 + Real.log (T : ℝ)) *
          gradCoordNorm g T i :=
        mul_nonneg (Real.sqrt_nonneg _) hnorm_nonneg
      nlinarith [hsq, hsum_nonneg, hprod_nonneg,
        sq_nonneg (∑ t ∈ Finset.Icc 1 T, |g t i| / Real.sqrt (t : ℝ) -
          Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i)]
    have hnorm_nonneg : 0 ≤ gradCoordNorm g T i := by
      rw [gradCoordNorm]
      exact Real.sqrt_nonneg _
    have hfinal : (1 - γ) * S T ≤
        C0 * (α / Real.sqrt (1 - β₂)) *
          (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i) := by
      calc (1 - γ) * S T ≤ C0 * G T := hST
        _ ≤ C0 * ((α / Real.sqrt (1 - β₂)) *
              ∑ t ∈ Finset.Icc 1 T, |g t i| / Real.sqrt (t : ℝ)) :=
            mul_le_mul_of_nonneg_left hGbound hC0pos.le
        _ ≤ C0 * ((α / Real.sqrt (1 - β₂)) *
              (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i)) := by
            apply mul_le_mul_of_nonneg_left _ hC0pos.le
            apply mul_le_mul_of_nonneg_left hcauchy
            positivity
        _ = C0 * (α / Real.sqrt (1 - β₂)) *
              (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i) := by ring
    have hSeq : S T = ∑ t ∈ Finset.Icc 1 T, (α / Real.sqrt (t : ℝ)) *
        ((m t i) ^ 2 / Real.sqrt (v_hat t i)) := by
      rw [hS_def]
      dsimp only
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_Icc] at ht
      have hsqrt_t : 0 < Real.sqrt (t : ℝ) := by
        apply Real.sqrt_pos.mpr
        exact_mod_cast ht.1
      have hsqrt_v : 0 < Real.sqrt (v_hat t i) :=
        Real.sqrt_pos.mpr (hvhat_pos t ht.1 ht.2 i)
      rw [hw_def]
      dsimp only
      field_simp
    rw [← hSeq]
    have h1γ : 0 < 1 - γ := by linarith
    have hC0le : C0 ≤ 1 / (1 - β₁) := by
      rw [hC0_def]
      apply one_div_le_one_div_of_le (by linarith)
      have : β₁ * s ≤ β₁ := by
        calc β₁ * s ≤ β₁ * 1 :=
              mul_le_mul_of_nonneg_left hs1.le hβ₁0
          _ = β₁ := mul_one _
      linarith
    have hcoeff_nonneg : 0 ≤ (α / Real.sqrt (1 - β₂)) *
        (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i) := by
      positivity
    have hbound2 : (1 - γ) * S T ≤
        (1 / (1 - β₁)) * (α / Real.sqrt (1 - β₂)) *
          (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i) := by
      have h := mul_le_mul_of_nonneg_right hC0le hcoeff_nonneg
      calc (1 - γ) * S T ≤ C0 * ((α / Real.sqrt (1 - β₂)) *
              (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i)) := by
            convert hfinal using 1
            ring
        _ ≤ (1 / (1 - β₁)) * ((α / Real.sqrt (1 - β₂)) *
              (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i)) := h
        _ = (1 / (1 - β₁)) * (α / Real.sqrt (1 - β₂)) *
              (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i) := by ring
    have hsqrt_1β : 0 < Real.sqrt (1 - β₂) :=
      Real.sqrt_pos.mpr (by linarith)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0:ℝ) <
      (1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂))]
    calc S T * ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂))
        = ((1 - γ) * S T) * ((1 - β₁) * Real.sqrt (1 - β₂)) := by ring
      _ ≤ ((1 / (1 - β₁)) * (α / Real.sqrt (1 - β₂)) *
            (Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i)) *
            ((1 - β₁) * Real.sqrt (1 - β₂)) := by
          apply mul_le_mul_of_nonneg_right hbound2
          positivity
      _ = α * Real.sqrt (1 + Real.log (T : ℝ)) * gradCoordNorm g T i := by
          field_simp
  -- sum over coordinates
  have hLHS : (∑ t ∈ Finset.Icc 1 T,
        (α / Real.sqrt (t : ℝ)) * (∑ i : Fin d, (m t i) ^ 2 /
          Real.sqrt (v_hat t i))) =
      ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T, (α / Real.sqrt (t : ℝ)) *
        ((m t i) ^ 2 / Real.sqrt (v_hat t i)) := by
    have h1 : (∑ t ∈ Finset.Icc 1 T,
          (α / Real.sqrt (t : ℝ)) * (∑ i : Fin d, (m t i) ^ 2 /
            Real.sqrt (v_hat t i))) =
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (α / Real.sqrt (t : ℝ)) *
          ((m t i) ^ 2 / Real.sqrt (v_hat t i)) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
    rw [h1, Finset.sum_comm]
  rw [hLHS]
  calc ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T, (α / Real.sqrt (t : ℝ)) *
        ((m t i) ^ 2 / Real.sqrt (v_hat t i))
      ≤ ∑ i : Fin d, (α * Real.sqrt (1 + Real.log (T : ℝ))) /
          ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
          gradCoordNorm g T i :=
        Finset.sum_le_sum (fun i _ => hcoord i)
    _ = (α * Real.sqrt (1 + Real.log (T : ℝ))) /
          ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
          (∑ i : Fin d, gradCoordNorm g T i) := by
        rw [Finset.mul_sum]

end Sub.S9465
