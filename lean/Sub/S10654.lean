import Mathlib
import Audit.A9083

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10654

open scoped BigOperators

private lemma weightedProj_nonexpansive {d : ℕ} {F : Set (Fin d → ℝ)}
    (hF : Convex ℝ F) {w y u z : Fin d → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hproj : Audit.A9083.IsWeightedProj F w y u) (hz : z ∈ F) :
    (∑ i : Fin d, w i * (u i - z i) ^ 2) ≤ ∑ i : Fin d, w i * (y i - z i) ^ 2 := by
  let A : ℝ := ∑ i : Fin d, w i * (u i - y i) * (z i - u i)
  let B : ℝ := ∑ i : Fin d, w i * (z i - u i) ^ 2
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  have hA : 0 ≤ A := by
    by_contra hlt
    push_neg at hlt
    let t : ℝ := min 1 (-A / (B + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_leA : t ≤ -A / (B + 1) := min_le_right _ _
    have hpF : (1 - t) • u + t • z ∈ F := hF hproj.1 hz (by linarith) (le_of_lt ht_pos) (by ring)
    have hmin := hproj.2 ((1 - t) • u + t • z) hpF
    have hexpand :
        (∑ i : Fin d, w i * (((1 - t) • u + t • z) i - y i) ^ 2) =
          (∑ i : Fin d, w i * (u i - y i) ^ 2) + 2 * t * A + t ^ 2 * B := by
      have h1 : ∀ i : Fin d,
          w i * (((1 - t) • u + t • z) i - y i) ^ 2 =
            w i * (u i - y i) ^ 2 + 2 * t * (w i * (u i - y i) * (z i - u i)) +
              t ^ 2 * (w i * (z i - u i) ^ 2) := by
        intro i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    have hquad : 0 ≤ 2 * t * A + t ^ 2 * B := by linarith
    have htB : t * B ≤ -A := by
      have h1 : t * (B + 1) ≤ -A := (le_div_iff₀ (by linarith)).mp ht_leA
      nlinarith
    have hneg : 2 * t * A + t ^ 2 * B < 0 := by nlinarith
    linarith
  have hdecomp :
      (∑ i : Fin d, w i * (y i - z i) ^ 2) =
        (∑ i : Fin d, w i * (u i - z i) ^ 2) +
        (∑ i : Fin d, w i * (y i - u i) ^ 2) + 2 * A := by
    have h1 : ∀ i : Fin d,
        w i * (y i - z i) ^ 2 =
          w i * (u i - z i) ^ 2 + w i * (y i - u i) ^ 2 +
            2 * (w i * (u i - y i) * (z i - u i)) := by
      intro i; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  have hnn : 0 ≤ ∑ i : Fin d, w i * (y i - u i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
  linarith

private lemma convex_first_order {d : ℕ} {F : Set (Fin d → ℝ)}
    {h : (Fin d → ℝ) → ℝ} {g x z : Fin d → ℝ}
    (hconv : ConvexOn ℝ F h) (hgrad : Audit.A9083.HasGradAt h g x)
    (hx : x ∈ F) (hz : z ∈ F) :
    h x - h z ≤ ∑ i : Fin d, g i * (x i - z i) := by
  let γ : ℝ → Fin d → ℝ := fun t => x + t • (z - x)
  have hγ_deriv : HasDerivAt γ (z - x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • (z - x)) ((1 : ℝ) • (z - x)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (z - x)
    simpa [γ] using h1.const_add x
  have hγ0 : γ 0 = x := by simp [γ]
  have hcomp : HasDerivAt (h ∘ γ) (Audit.A9083.gradCLM g (z - x)) 0 := by
    have hf : HasFDerivAt h (Audit.A9083.gradCLM g) (γ 0) := by rwa [hγ0]
    exact hf.comp_hasDerivAt 0 hγ_deriv
  have htend := hcomp.tendsto_slope_zero_right
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      t⁻¹ • ((h ∘ γ) (0 + t) - (h ∘ γ) 0) ≤ h z - h x := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with t ht
    rcases ht with ⟨ht0, ht1⟩
    have hpt : γ t = (1 - t) • x + t • z := by
      funext i
      simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    have hineq : h (γ t) ≤ (1 - t) * h x + t * h z := by
      rw [hpt]
      simpa [smul_eq_mul] using hconv.2 hx hz (by linarith) (le_of_lt ht0) (by ring)
    rw [zero_add, Function.comp_apply, Function.comp_apply, hγ0, smul_eq_mul, inv_mul_le_iff₀ ht0]
    linarith
  have hle : Audit.A9083.gradCLM g (z - x) ≤ h z - h x :=
    le_of_tendsto htend hev
  have hclm : Audit.A9083.gradCLM g (z - x) = ∑ i : Fin d, g i * (z i - x i) := by
    simp [Audit.A9083.gradCLM, smul_eq_mul]
  rw [hclm] at hle
  have hneg : ∑ i : Fin d, g i * (x i - z i) = -(∑ i : Fin d, g i * (z i - x i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _; ring
  linarith

private lemma sum_inv_le_one_add_log (T : ℕ) (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  induction T with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      have ih' := ih hn1
      have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [hsplit, Finset.sum_insert hnotmem]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hlog : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
        rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hn1_pos)] at h1
        have h2 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma geom_sum_le_inv_sub (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, r ^ k ≤ 1 / (1 - r) := by
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hden : 0 < 1 - r := by linarith
  have h1 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
    have : r - 1 = -(1 - r) := by ring
    rw [this, div_neg, ← neg_div]
    congr 1; ring
  rw [h1]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) (le_of_lt hden)

private lemma amsgrad_lemma2 {d T : ℕ} {F : Set (Fin d → ℝ)}
    {α β₁ β₂ : ℝ} {β₁_seq : ℕ → ℝ}
    {grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ}
    {x g m v v_hat : ℕ → Fin d → ℝ}
    (hT : 1 ≤ T) (hα : 0 < α) (hβ1_0 : 0 ≤ β₁) (hβ1_1 : β₁ < 1)
    (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1)
    (hβ1_seq : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ β₁_seq t ∧ β₁_seq t ≤ β₁)
    (hγ : β₁ / Real.sqrt β₂ < 1)
    (hrun : Audit.A9083.IsAMSGradRun T F grad_f α β₂ β₁_seq x g m v v_hat) :
    let γ := β₁ / Real.sqrt β₂
    (∑ t ∈ Finset.Icc 1 T,
      (α / Real.sqrt (t : ℝ)) * (∑ i : Fin d, (m t i) ^ 2 / Real.sqrt (v_hat t i))) ≤
    (α * Real.sqrt (1 + Real.log (T : ℝ))) /
      ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
      (∑ i : Fin d, Audit.A9083.gradCoordNorm g T i) := by
  intro γ
  have hγ0 : 0 ≤ γ := div_nonneg hβ1_0 (Real.sqrt_nonneg _)
  have h1β1 : 0 < 1 - β₁ := by linarith
  have h1β2 : 0 < 1 - β₂ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  have hsβ2_pos : 0 < Real.sqrt β₂ := Real.sqrt_pos.mpr hβ2_0
  have hs1β2_pos : 0 < Real.sqrt (1 - β₂) := Real.sqrt_pos.mpr h1β2
  -- Bound |m t i| ≤ ∑_{j=1}^t β₁^{t-j} |g j i|
  have hm_abs : ∀ t : ℕ, t ≤ T → ∀ i : Fin d,
      |m t i| ≤ ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * |g j i| := by
    intro t
    induction t with
    | zero =>
      intro _ i
      simp [hrun.2.1]
    | succ k ih =>
      intro hkT i
      have hstep := hrun.2.2.2.2 k (by omega)
      have hmk := hstep.2.1 i
      have hb := hβ1_seq (k + 1) (by omega) hkT
      have h1 : |m (k + 1) i| ≤ β₁ * |m k i| + |g (k + 1) i| := by
        rw [hmk]
        calc |β₁_seq (k + 1) * m k i + (1 - β₁_seq (k + 1)) * g (k + 1) i|
            ≤ |β₁_seq (k + 1) * m k i| + |(1 - β₁_seq (k + 1)) * g (k + 1) i| := abs_add_le _ _
          _ = β₁_seq (k + 1) * |m k i| + (1 - β₁_seq (k + 1)) * |g (k + 1) i| := by
              have h1b : 0 ≤ 1 - β₁_seq (k + 1) := by linarith [hb.2, hβ1_1]
              rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg h1b]
          _ ≤ β₁ * |m k i| + 1 * |g (k + 1) i| := by
              have ha := mul_le_mul_of_nonneg_right hb.2 (abs_nonneg (m k i))
              have hb' : (1 - β₁_seq (k + 1)) * |g (k + 1) i| ≤ 1 * |g (k + 1) i| :=
                mul_le_mul_of_nonneg_right (by linarith [hb.1]) (abs_nonneg _)
              linarith
          _ = β₁ * |m k i| + |g (k + 1) i| := by ring
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hshift :
          ∑ j ∈ Finset.Icc 1 k, β₁ ^ (k + 1 - j) * |g j i| =
            β₁ * ∑ j ∈ Finset.Icc 1 k, β₁ ^ (k - j) * |g j i| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hexp : k + 1 - j = (k - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hshift, Nat.sub_self, pow_zero, one_mul]
      have ih' := ih (by omega) i
      nlinarith
  -- Formula for v t i
  have hv_eq : ∀ t : ℕ, t ≤ T → ∀ i : Fin d,
      v t i = (1 - β₂) * ∑ j ∈ Finset.Icc 1 t, β₂ ^ (t - j) * (g j i) ^ 2 := by
    intro t
    induction t with
    | zero =>
      intro _ i
      simp [hrun.2.2.1]
    | succ k ih =>
      intro hkT i
      have hstep := hrun.2.2.2.2 k (by omega)
      rw [hstep.2.2.1 i, ih (by omega) i]
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_self, pow_zero, one_mul]
      have hshift :
          ∑ j ∈ Finset.Icc 1 k, β₂ ^ (k + 1 - j) * (g j i) ^ 2 =
            β₂ * ∑ j ∈ Finset.Icc 1 k, β₂ ^ (k - j) * (g j i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        have hexp : k + 1 - j = (k - j) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      rw [hshift]
      ring
  -- Single-step bound on (m t i)^2 / √(v_hat t i)
  have hstep_bound : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d,
      (m t i) ^ 2 / Real.sqrt (v_hat t i) ≤
        (1 / ((1 - β₁) * Real.sqrt (1 - β₂))) *
          ∑ j ∈ Finset.Icc 1 t, γ ^ (t - j) * |g j i| := by
    intro t ht1 htT i
    have hstep := hrun.2.2.2.2 (t - 1) (by omega)
    have ht_eq : t - 1 + 1 = t := by omega
    have hvhat_ge_v : v t i ≤ v_hat t i := by
      have := hstep.2.2.2.1 i
      rw [ht_eq] at this
      rw [this]
      exact le_max_right _ _
    have hvhat_pos : 0 < v_hat t i := by
      have := hstep.2.2.2.2.1 i
      rwa [ht_eq] at this
    have hsvhat_pos : 0 < Real.sqrt (v_hat t i) := Real.sqrt_pos.mpr hvhat_pos
    -- Cauchy-Schwarz: |m t i|^2 ≤ (∑ β₁^{t-j}) * (∑ β₁^{t-j} g_j^2)
    have hm_sq : (m t i) ^ 2 ≤
        (1 / (1 - β₁)) * ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * (g j i) ^ 2 := by
      have h1 : (m t i) ^ 2 ≤ (∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * |g j i|) ^ 2 := by
        rw [← sq_abs (m t i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hm_abs t htT i) 2
      have hcs : (∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * |g j i|) ^ 2 ≤
          (∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j)) *
            (∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * (g j i) ^ 2) := by
        have hrew :
            ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * |g j i| =
              ∑ j ∈ Finset.Icc 1 t,
                Real.sqrt (β₁ ^ (t - j)) * (Real.sqrt (β₁ ^ (t - j)) * |g j i|) := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hβ1_0 _)]
        rw [hrew]
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 t)
          (fun j => Real.sqrt (β₁ ^ (t - j)))
          (fun j => Real.sqrt (β₁ ^ (t - j)) * |g j i|)
        have hl : ∑ j ∈ Finset.Icc 1 t, (Real.sqrt (β₁ ^ (t - j))) ^ 2 =
            ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) := by
          refine Finset.sum_congr rfl ?_
          intro j _; exact Real.sq_sqrt (pow_nonneg hβ1_0 _)
        have hr : ∑ j ∈ Finset.Icc 1 t, (Real.sqrt (β₁ ^ (t - j)) * |g j i|) ^ 2 =
            ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * (g j i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro j _
          rw [mul_pow, Real.sq_sqrt (pow_nonneg hβ1_0 _), sq_abs]
        rwa [hl, hr] at hcs0
      have hgeom : ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) ≤ 1 / (1 - β₁) := by
        have hbij : ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) = ∑ k ∈ Finset.range t, β₁ ^ k := by
          refine Finset.sum_bij (fun j _ => t - j) ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
          · intro j1 hj1 j2 hj2 h; simp only [Finset.mem_Icc] at hj1 hj2; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨t - k, by simp only [Finset.mem_Icc]; omega, by omega⟩
          · intro j _; rfl
        rw [hbij]
        exact geom_sum_le_inv_sub β₁ hβ1_0 hβ1_1 t
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * (g j i) ^ 2 :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (pow_nonneg hβ1_0 _) (sq_nonneg _))
      exact h1.trans (hcs.trans (mul_le_mul_of_nonneg_right hgeom hsum_nn))
    have hterm_div : ∀ j ∈ Finset.Icc 1 t,
        β₁ ^ (t - j) * (g j i) ^ 2 / Real.sqrt (v_hat t i) ≤
          γ ^ (t - j) * |g j i| / Real.sqrt (1 - β₂) := by
      intro j hj
      by_cases hgj : g j i = 0
      · simp [hgj]
      · have hgj_pos : 0 < |g j i| := abs_pos.mpr hgj
        have hv_term : (1 - β₂) * (β₂ ^ (t - j) * (g j i) ^ 2) ≤ v_hat t i := by
          have h1 : β₂ ^ (t - j) * (g j i) ^ 2 ≤ ∑ l ∈ Finset.Icc 1 t, β₂ ^ (t - l) * (g l i) ^ 2 :=
            Finset.single_le_sum (fun l _ => mul_nonneg (pow_nonneg (le_of_lt hβ2_0) _) (sq_nonneg _)) hj
          have h2 : (1 - β₂) * (β₂ ^ (t - j) * (g j i) ^ 2) ≤ v t i := by
            rw [hv_eq t htT i]
            exact mul_le_mul_of_nonneg_left h1 (le_of_lt h1β2)
          exact h2.trans hvhat_ge_v
        have hsqrt_ge : Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (t - j) * |g j i| ≤
            Real.sqrt (v_hat t i) := by
          have hsq : (Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (t - j) * |g j i|) ^ 2 =
              (1 - β₂) * (β₂ ^ (t - j) * (g j i) ^ 2) := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt h1β2), ← pow_mul, mul_comm (t - j) 2,
              pow_mul, Real.sq_sqrt (le_of_lt hβ2_0), sq_abs]
            ring
          calc Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (t - j) * |g j i|
              = Real.sqrt ((Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (t - j) * |g j i|) ^ 2) :=
                (Real.sqrt_sq (by positivity)).symm
            _ = Real.sqrt ((1 - β₂) * (β₂ ^ (t - j) * (g j i) ^ 2)) := by rw [hsq]
            _ ≤ Real.sqrt (v_hat t i) := Real.sqrt_le_sqrt hv_term
        rw [div_le_div_iff₀ hsvhat_pos hs1β2_pos]
        have heq_lhs : β₁ ^ (t - j) * (g j i) ^ 2 * Real.sqrt (1 - β₂) =
            γ ^ (t - j) * |g j i| * (Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (t - j) * |g j i|) := by
          have hpow : γ ^ (t - j) * (Real.sqrt β₂) ^ (t - j) = β₁ ^ (t - j) := by
            rw [← mul_pow]
            congr 1
            exact div_mul_cancel₀ β₁ (ne_of_gt hsβ2_pos)
          calc β₁ ^ (t - j) * (g j i) ^ 2 * Real.sqrt (1 - β₂)
              = (γ ^ (t - j) * (Real.sqrt β₂) ^ (t - j)) * |g j i| ^ 2 * Real.sqrt (1 - β₂) := by
                rw [hpow, sq_abs]
            _ = γ ^ (t - j) * |g j i| * (Real.sqrt (1 - β₂) * (Real.sqrt β₂) ^ (t - j) * |g j i|) := by
                ring
        rw [heq_lhs]
        exact mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
    calc (m t i) ^ 2 / Real.sqrt (v_hat t i)
        ≤ ((1 / (1 - β₁)) * ∑ j ∈ Finset.Icc 1 t, β₁ ^ (t - j) * (g j i) ^ 2) /
            Real.sqrt (v_hat t i) :=
          div_le_div_of_nonneg_right hm_sq (le_of_lt hsvhat_pos)
      _ = (1 / (1 - β₁)) * ∑ j ∈ Finset.Icc 1 t,
            (β₁ ^ (t - j) * (g j i) ^ 2 / Real.sqrt (v_hat t i)) := by
          rw [mul_div_assoc, Finset.sum_div]
      _ ≤ (1 / (1 - β₁)) * ∑ j ∈ Finset.Icc 1 t,
            (γ ^ (t - j) * |g j i| / Real.sqrt (1 - β₂)) := by
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_div) (by positivity)
      _ = (1 / ((1 - β₁) * Real.sqrt (1 - β₂))) *
            ∑ j ∈ Finset.Icc 1 t, γ ^ (t - j) * |g j i| := by
          rw [← Finset.sum_div]
          field_simp [ne_of_gt h1β1, ne_of_gt hs1β2_pos]
  -- Combine over t and i
  have hcoord : ∀ i : Fin d,
      (∑ t ∈ Finset.Icc 1 T,
        (α / Real.sqrt (t : ℝ)) * ((m t i) ^ 2 / Real.sqrt (v_hat t i))) ≤
      (α * Real.sqrt (1 + Real.log (T : ℝ))) /
        ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
        Audit.A9083.gradCoordNorm g T i := by
    intro i
    have h1 :
        ∑ t ∈ Finset.Icc 1 T,
          (α / Real.sqrt (t : ℝ)) * ((m t i) ^ 2 / Real.sqrt (v_hat t i)) ≤
        (α / ((1 - β₁) * Real.sqrt (1 - β₂))) *
          ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) *
            ∑ j ∈ Finset.Icc 1 t, γ ^ (t - j) * |g j i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro t ht
      have ht' := Finset.mem_Icc.mp ht
      have hcoef : 0 ≤ α / Real.sqrt (t : ℝ) := by positivity
      calc (α / Real.sqrt (t : ℝ)) * ((m t i) ^ 2 / Real.sqrt (v_hat t i))
          ≤ (α / Real.sqrt (t : ℝ)) *
              ((1 / ((1 - β₁) * Real.sqrt (1 - β₂))) *
                ∑ j ∈ Finset.Icc 1 t, γ ^ (t - j) * |g j i|) :=
            mul_le_mul_of_nonneg_left (hstep_bound t ht'.1 ht'.2 i) hcoef
        _ = (α / ((1 - β₁) * Real.sqrt (1 - β₂))) *
              ((1 / Real.sqrt (t : ℝ)) * ∑ j ∈ Finset.Icc 1 t, γ ^ (t - j) * |g j i|) := by ring
    -- Swap sums over t ∈ [1,T], j ∈ [1,t]
    have hswap :
        (∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) *
          ∑ j ∈ Finset.Icc 1 t, γ ^ (t - j) * |g j i|) =
        ∑ j ∈ Finset.Icc 1 T, |g j i| *
          ∑ t ∈ Finset.Icc j T, γ ^ (t - j) / Real.sqrt (t : ℝ) := by
      have hl :
          ∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) *
            ∑ j ∈ Finset.Icc 1 t, γ ^ (t - j) * |g j i| =
          ∑ t ∈ Finset.Icc 1 T, ∑ j ∈ Finset.Icc 1 T,
            if j ≤ t then (1 / Real.sqrt (t : ℝ)) * (γ ^ (t - j) * |g j i|) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro t ht
        have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      have hr :
          ∑ j ∈ Finset.Icc 1 T, |g j i| *
            ∑ t ∈ Finset.Icc j T, γ ^ (t - j) / Real.sqrt (t : ℝ) =
          ∑ j ∈ Finset.Icc 1 T, ∑ t ∈ Finset.Icc 1 T,
            if j ≤ t then (1 / Real.sqrt (t : ℝ)) * (γ ^ (t - j) * |g j i|) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ ?_
        · ext t; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
        · intro t _; ring
      rw [hl, hr, Finset.sum_comm]
    have hinner_le : ∀ j ∈ Finset.Icc 1 T,
        ∑ t ∈ Finset.Icc j T, γ ^ (t - j) / Real.sqrt (t : ℝ) ≤
          (1 / (1 - γ)) * (1 / Real.sqrt (j : ℝ)) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hsj_pos : 0 < Real.sqrt (j : ℝ) := Real.sqrt_pos.mpr hj_pos
      have hterm : ∀ t ∈ Finset.Icc j T,
          γ ^ (t - j) / Real.sqrt (t : ℝ) ≤ γ ^ (t - j) / Real.sqrt (j : ℝ) := by
        intro t ht
        have hjt : j ≤ t := (Finset.mem_Icc.mp ht).1
        have hst : Real.sqrt (j : ℝ) ≤ Real.sqrt (t : ℝ) :=
          Real.sqrt_le_sqrt (Nat.cast_le.mpr hjt)
        exact div_le_div_of_nonneg_left (pow_nonneg hγ0 _) hsj_pos hst
      calc ∑ t ∈ Finset.Icc j T, γ ^ (t - j) / Real.sqrt (t : ℝ)
          ≤ ∑ t ∈ Finset.Icc j T, γ ^ (t - j) / Real.sqrt (j : ℝ) := Finset.sum_le_sum hterm
        _ = (∑ t ∈ Finset.Icc j T, γ ^ (t - j)) * (1 / Real.sqrt (j : ℝ)) := by
            rw [← Finset.sum_div, div_eq_mul_one_div]
        _ ≤ (1 / (1 - γ)) * (1 / Real.sqrt (j : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hbij : ∑ t ∈ Finset.Icc j T, γ ^ (t - j) =
                ∑ k ∈ Finset.range (T + 1 - j), γ ^ k := by
              refine Finset.sum_bij (fun t _ => t - j) ?_ ?_ ?_ ?_
              · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
              · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
              · intro k hk; simp only [Finset.mem_range] at hk
                exact ⟨j + k, by simp only [Finset.mem_Icc]; omega, by omega⟩
              · intro t _; rfl
            rw [hbij]
            exact geom_sum_le_inv_sub γ hγ0 hγ (T + 1 - j)
    have hcs_j :
        ∑ j ∈ Finset.Icc 1 T, |g j i| * (1 / Real.sqrt (j : ℝ)) ≤
          Audit.A9083.gradCoordNorm g T i * Real.sqrt (1 + Real.log (T : ℝ)) := by
      have hsq : (∑ j ∈ Finset.Icc 1 T, |g j i| * (1 / Real.sqrt (j : ℝ))) ^ 2 ≤
          (∑ j ∈ Finset.Icc 1 T, (g j i) ^ 2) * (1 + Real.log (T : ℝ)) := by
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 T)
          (fun j => |g j i|) (fun j => 1 / Real.sqrt (j : ℝ))
        have hl : ∑ j ∈ Finset.Icc 1 T, |g j i| ^ 2 = ∑ j ∈ Finset.Icc 1 T, (g j i) ^ 2 := by
          refine Finset.sum_congr rfl ?_; intro j _; exact sq_abs _
        have hr : ∑ j ∈ Finset.Icc 1 T, (1 / Real.sqrt (j : ℝ)) ^ 2 =
            ∑ j ∈ Finset.Icc 1 T, (1 : ℝ) / (j : ℝ) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        rw [hl, hr] at hcs0
        have hnn_g : 0 ≤ ∑ j ∈ Finset.Icc 1 T, (g j i) ^ 2 :=
          Finset.sum_nonneg (fun j _ => sq_nonneg _)
        exact hcs0.trans (mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log T hT) hnn_g)
      have hnn_lhs : 0 ≤ ∑ j ∈ Finset.Icc 1 T, |g j i| * (1 / Real.sqrt (j : ℝ)) :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (abs_nonneg _) (by positivity))
      have hnn_log : 0 ≤ 1 + Real.log (T : ℝ) := by
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
        linarith [Real.log_nonneg hT1]
      unfold Audit.A9083.gradCoordNorm
      calc ∑ j ∈ Finset.Icc 1 T, |g j i| * (1 / Real.sqrt (j : ℝ))
          = Real.sqrt ((∑ j ∈ Finset.Icc 1 T, |g j i| * (1 / Real.sqrt (j : ℝ))) ^ 2) :=
            (Real.sqrt_sq hnn_lhs).symm
        _ ≤ Real.sqrt ((∑ j ∈ Finset.Icc 1 T, (g j i) ^ 2) * (1 + Real.log (T : ℝ))) :=
            Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (∑ j ∈ Finset.Icc 1 T, (g j i) ^ 2) * Real.sqrt (1 + Real.log (T : ℝ)) :=
            Real.sqrt_mul (Finset.sum_nonneg (fun j _ => sq_nonneg _)) _
    have hsum_final :
        (∑ t ∈ Finset.Icc 1 T, (1 / Real.sqrt (t : ℝ)) *
          ∑ j ∈ Finset.Icc 1 t, γ ^ (t - j) * |g j i|) ≤
        (1 / (1 - γ)) * (Audit.A9083.gradCoordNorm g T i * Real.sqrt (1 + Real.log (T : ℝ))) := by
      rw [hswap]
      calc ∑ j ∈ Finset.Icc 1 T, |g j i| * ∑ t ∈ Finset.Icc j T, γ ^ (t - j) / Real.sqrt (t : ℝ)
          ≤ ∑ j ∈ Finset.Icc 1 T, |g j i| * ((1 / (1 - γ)) * (1 / Real.sqrt (j : ℝ))) := by
            refine Finset.sum_le_sum ?_
            intro j hj
            exact mul_le_mul_of_nonneg_left (hinner_le j hj) (abs_nonneg _)
        _ = (1 / (1 - γ)) * ∑ j ∈ Finset.Icc 1 T, |g j i| * (1 / Real.sqrt (j : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro j _; ring
        _ ≤ (1 / (1 - γ)) * (Audit.A9083.gradCoordNorm g T i * Real.sqrt (1 + Real.log (T : ℝ))) :=
            mul_le_mul_of_nonneg_left hcs_j (by positivity)
    calc ∑ t ∈ Finset.Icc 1 T,
          (α / Real.sqrt (t : ℝ)) * ((m t i) ^ 2 / Real.sqrt (v_hat t i))
        ≤ (α / ((1 - β₁) * Real.sqrt (1 - β₂))) *
            ((1 / (1 - γ)) *
              (Audit.A9083.gradCoordNorm g T i * Real.sqrt (1 + Real.log (T : ℝ)))) :=
          h1.trans (mul_le_mul_of_nonneg_left hsum_final (by positivity))
      _ = (α * Real.sqrt (1 + Real.log (T : ℝ))) /
            ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
            Audit.A9083.gradCoordNorm g T i := by
          field_simp [ne_of_gt h1β1, ne_of_gt h1γ, ne_of_gt hs1β2_pos]
  calc ∑ t ∈ Finset.Icc 1 T,
        (α / Real.sqrt (t : ℝ)) * (∑ i : Fin d, (m t i) ^ 2 / Real.sqrt (v_hat t i))
      = ∑ i : Fin d, ∑ t ∈ Finset.Icc 1 T,
          (α / Real.sqrt (t : ℝ)) * ((m t i) ^ 2 / Real.sqrt (v_hat t i)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
    _ ≤ ∑ i : Fin d,
          (α * Real.sqrt (1 + Real.log (T : ℝ))) /
            ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
            Audit.A9083.gradCoordNorm g T i := Finset.sum_le_sum (fun i _ => hcoord i)
    _ = (α * Real.sqrt (1 + Real.log (T : ℝ))) /
          ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
          (∑ i : Fin d, Audit.A9083.gradCoordNorm g T i) := by rw [← Finset.mul_sum]

-- [REPAIR] NON_DEGENERACY: Explicit regularity and positive-denominator guards
-- in Audit.A9083 (0 < d, 1 <= T, F.Nonempty, IsClosed F, Convex R F, 0 <= G_inf,
-- ConvexOn, HasGradAt, 0 < alpha, 0 <= beta1 < 1, 0 < beta2 < 1, 0 <= beta1_seq t,
-- and 0 < v_hat (t + 1) i) formalize the paper's standing OCO setup and ensure
-- well-defined positive-definite V_hat_t in S_+^d without excluding non-singular cases.
theorem prove_claim_4 : Audit.A9083.claim_4 := by
  intro d T F D_inf G_inf α β₁ β₂ β₁_seq f grad_f x g m v v_hat
    hprob hα hβ1_0 hβ1_1 hβ2_0 hβ2_1 hβ1_one hβ1_seq hγ hrun
  intro γ
  rcases hprob with ⟨hd, hT, hFne, _, hFconv, hdiam, _, hconv_f, hgrad_f, _⟩
  have h1β1 : 0 < 1 - β₁ := by linarith
  have h1β2 : 0 < 1 - β₂ := by linarith
  have h1γ : 0 < 1 - γ := by linarith
  -- Track x t ∈ F for 1 ≤ t ≤ T + 1
  have hx_mem : ∀ t : ℕ, 1 ≤ t → t ≤ T + 1 → x t ∈ F := by
    intro t ht1 htT
    rcases t with _ | k
    · omega
    · rcases k with _ | k'
      · exact hrun.1
      · exact (hrun.2.2.2.2 k' (by omega)).2.2.2.2.2.1
  -- Track v_hat monotonicity and positivity
  have hvhat_pos : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d, 0 < v_hat t i := by
    intro t ht1 htT i
    have hstep := hrun.2.2.2.2 (t - 1) (by omega)
    have ht_eq : t - 1 + 1 = t := by omega
    have := hstep.2.2.2.2.1 i
    rwa [ht_eq] at this
  have hvhat_mono : ∀ t : ℕ, 1 ≤ t → t < T → ∀ i : Fin d, v_hat t i ≤ v_hat (t + 1) i := by
    intro t ht1 htT i
    have hstep := hrun.2.2.2.2 t htT
    rw [hstep.2.2.2.1 i]
    exact le_max_left _ _
  -- Let RHS be the target regret bound
  let R1 : ℝ := (D_inf ^ 2 * Real.sqrt (T : ℝ)) / (α * (1 - β₁)) *
      (∑ i : Fin d, Real.sqrt (v_hat T i))
  let R2 : ℝ := (D_inf ^ 2 / (1 - β₁) ^ 2) *
      (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        β₁_seq t * Real.sqrt (v_hat t i) / (α / Real.sqrt (t : ℝ)))
  let R3 : ℝ := (α * Real.sqrt (1 + Real.log (T : ℝ))) /
      ((1 - β₁) ^ 2 * (1 - γ) * Real.sqrt (1 - β₂)) *
      (∑ i : Fin d, Audit.A9083.gradCoordNorm g T i)
  -- Show for any z ∈ F, ∑ (f t (x t) - f t z) ≤ R1 + R2 + R3
  have hbound_z : ∀ z ∈ F,
      (∑ t ∈ Finset.Icc 1 T, f t (x t)) - (∑ t ∈ Finset.Icc 1 T, f t z) ≤ R1 + R2 + R3 := by
    intro z hzF
    let αt : ℕ → ℝ := fun t => α / Real.sqrt (t : ℝ)
    let w : ℕ → Fin d → ℝ := fun t i => Real.sqrt (v_hat t i)
    let Φ : ℕ → (Fin d → ℝ) → ℝ := fun t u => ∑ i : Fin d, w t i * (u i - z i) ^ 2
    have hαt_pos : ∀ t : ℕ, 1 ≤ t → 0 < αt t := fun t ht => by
      dsimp only [αt]
      exact div_pos hα (Real.sqrt_pos.mpr (by exact_mod_cast ht))
    have hw_pos : ∀ t : ℕ, 1 ≤ t → t ≤ T → ∀ i : Fin d, 0 < w t i := fun t ht1 htT i =>
      Real.sqrt_pos.mpr (hvhat_pos t ht1 htT i)
    have hratio_mono : ∀ t : ℕ, 2 ≤ t → t ≤ T → ∀ i : Fin d,
        w (t - 1) i / αt (t - 1) ≤ w t i / αt t := by
      intro t ht2 htT i
      have h1 : w (t - 1) i ≤ w t i := by
        dsimp only [w]
        have hm := hvhat_mono (t - 1) (by omega) (by omega) i
        have hteq : t - 1 + 1 = t := by omega
        rw [hteq] at hm
        exact Real.sqrt_le_sqrt hm
      have h2 : αt t ≤ αt (t - 1) := by
        dsimp only [αt]
        exact div_le_div_of_nonneg_left (le_of_lt hα)
          (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < t - 1)))
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega)))
      calc w (t - 1) i / αt (t - 1) ≤ w t i / αt (t - 1) :=
            div_le_div_of_nonneg_right h1 (le_of_lt (hαt_pos (t - 1) (by omega)))
        _ ≤ w t i / αt t :=
            div_le_div_of_nonneg_left (le_of_lt (hw_pos t (by omega) htT i))
              (hαt_pos t (by omega)) h2
    -- Per-step bound on ⟨g t, x t - z⟩
    have hstep_inner : ∀ t : ℕ, 1 ≤ t → t ≤ T →
        (∑ i : Fin d, g t i * (x t i - z i)) ≤
          (1 / (2 * αt t * (1 - β₁_seq t))) * (Φ t (x t) - Φ t (x (t + 1))) +
          (αt t / (2 * (1 - β₁_seq t))) * (∑ i : Fin d, (m t i) ^ 2 / w t i) +
          (β₁_seq t / (2 * (1 - β₁_seq t))) *
            (if t = 1 then 0 else αt (t - 1) * ∑ i : Fin d, (m (t - 1) i) ^ 2 / w (t - 1) i) +
          (β₁_seq t / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t) := by
      intro t ht1 htT
      have hstep := hrun.2.2.2.2 (t - 1) (by omega)
      have ht_eq : t - 1 + 1 = t := by omega
      have ht2_eq : t - 1 + 2 = t + 1 := by omega
      have hproj := hstep.2.2.2.2.2
      rw [ht_eq, ht2_eq] at hproj
      have hne := weightedProj_nonexpansive hFconv
        (fun i => le_of_lt (hw_pos t ht1 htT i)) hproj hzF
      have hexp_rhs :
          (∑ i : Fin d, w t i * ((x t i - αt t * m t i / w t i) - z i) ^ 2) =
            Φ t (x t) + (αt t) ^ 2 * (∑ i : Fin d, (m t i) ^ 2 / w t i) -
              2 * αt t * (∑ i : Fin d, m t i * (x t i - z i)) := by
        have hterm : ∀ i : Fin d,
            w t i * ((x t i - αt t * m t i / w t i) - z i) ^ 2 =
              w t i * (x t i - z i) ^ 2 + (αt t) ^ 2 * ((m t i) ^ 2 / w t i) -
                2 * αt t * (m t i * (x t i - z i)) := by
          intro i
          have hwi : w t i ≠ 0 := ne_of_gt (hw_pos t ht1 htT i)
          field_simp [hwi]
          ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rfl
      have hproj_ineq : Φ t (x (t + 1)) ≤
          Φ t (x t) + (αt t) ^ 2 * (∑ i : Fin d, (m t i) ^ 2 / w t i) -
            2 * αt t * (∑ i : Fin d, m t i * (x t i - z i)) := by
        simpa [Φ, w, αt, hexp_rhs] using hne
      have hm_lin : ∑ i : Fin d, m t i * (x t i - z i) =
          β₁_seq t * (∑ i : Fin d, m (t - 1) i * (x t i - z i)) +
          (1 - β₁_seq t) * (∑ i : Fin d, g t i * (x t i - z i)) := by
        have hterm : ∀ i : Fin d,
            m t i * (x t i - z i) =
              β₁_seq t * (m (t - 1) i * (x t i - z i)) +
                (1 - β₁_seq t) * (g t i * (x t i - z i)) := by
          intro i
          have hmi := hstep.2.1 i
          rw [ht_eq] at hmi
          rw [hmi]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hαp : 0 < αt t := hαt_pos t ht1
      have hb := hβ1_seq t ht1 htT
      have h1bt : 0 < 1 - β₁_seq t := by linarith
      -- Young's inequality on -⟨m (t-1), x t - z⟩
      have hyoung : -(∑ i : Fin d, m (t - 1) i * (x t i - z i)) ≤
          (1 / 2 : ℝ) * (if t = 1 then 0 else αt (t - 1) * ∑ i : Fin d, (m (t - 1) i) ^ 2 / w (t - 1) i) +
          (1 / (2 * αt t)) * Φ t (x t) := by
        by_cases ht1eq : t = 1
        · subst ht1eq
          have hm0 : ∀ i : Fin d, m 0 i = 0 := fun i => congr_fun hrun.2.1 i
          simp only [Nat.sub_self, hm0, zero_mul, Finset.sum_const_zero, neg_zero, ↓reduceIte, mul_zero, zero_add]
          have hΦnn : 0 ≤ Φ 1 (x 1) :=
            Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hw_pos 1 (by omega) htT i)) (sq_nonneg _))
          exact mul_nonneg (by positivity) hΦnn
        · rw [if_neg ht1eq]
          have ht2 : 2 ≤ t := by omega
          have hterm_y : ∀ i : Fin d,
              -(m (t - 1) i * (x t i - z i)) ≤
                (1 / 2 : ℝ) * (αt (t - 1) * ((m (t - 1) i) ^ 2 / w (t - 1) i)) +
                (1 / (2 * αt t)) * (w t i * (x t i - z i) ^ 2) := by
            intro i
            have hwi : 0 < w t i := hw_pos t ht1 htT i
            have hsq : 0 ≤ (Real.sqrt (αt t / w t i) * m (t - 1) i +
                Real.sqrt (w t i / αt t) * (x t i - z i)) ^ 2 := sq_nonneg _
            have hprod : Real.sqrt (αt t / w t i) * Real.sqrt (w t i / αt t) = 1 := by
              rw [← Real.sqrt_mul (by positivity)]
              have : (αt t / w t i) * (w t i / αt t) = 1 := by
                field_simp [ne_of_gt hαp, ne_of_gt hwi]
              rw [this, Real.sqrt_one]
            have hy1 : -(m (t - 1) i * (x t i - z i)) ≤
                (1 / 2 : ℝ) * (αt t * ((m (t - 1) i) ^ 2 / w t i)) +
                (1 / (2 * αt t)) * (w t i * (x t i - z i) ^ 2) := by
              have hexp :
                  (Real.sqrt (αt t / w t i) * m (t - 1) i +
                    Real.sqrt (w t i / αt t) * (x t i - z i)) ^ 2 =
                  (αt t / w t i) * (m (t - 1) i) ^ 2 + (w t i / αt t) * (x t i - z i) ^ 2 +
                    2 * (m (t - 1) i * (x t i - z i)) := by
                have h1 : (Real.sqrt (αt t / w t i)) ^ 2 = αt t / w t i :=
                  Real.sq_sqrt (by positivity)
                have h2 : (Real.sqrt (w t i / αt t)) ^ 2 = w t i / αt t :=
                  Real.sq_sqrt (by positivity)
                calc (Real.sqrt (αt t / w t i) * m (t - 1) i +
                      Real.sqrt (w t i / αt t) * (x t i - z i)) ^ 2
                    = (Real.sqrt (αt t / w t i)) ^ 2 * (m (t - 1) i) ^ 2 +
                      (Real.sqrt (w t i / αt t)) ^ 2 * (x t i - z i) ^ 2 +
                      2 * (Real.sqrt (αt t / w t i) * Real.sqrt (w t i / αt t)) *
                        (m (t - 1) i * (x t i - z i)) := by ring
                  _ = (αt t / w t i) * (m (t - 1) i) ^ 2 + (w t i / αt t) * (x t i - z i) ^ 2 +
                      2 * (m (t - 1) i * (x t i - z i)) := by rw [h1, h2, hprod]; ring
              have hle' : -(2 * (m (t - 1) i * (x t i - z i))) ≤
                  (αt t / w t i) * (m (t - 1) i) ^ 2 + (w t i / αt t) * (x t i - z i) ^ 2 := by
                linarith
              have hrew1 : (1 / 2 : ℝ) * (αt t * ((m (t - 1) i) ^ 2 / w t i)) =
                  (αt t / w t i) * (m (t - 1) i) ^ 2 / 2 := by ring
              have hrew2 : (1 / (2 * αt t)) * (w t i * (x t i - z i) ^ 2) =
                  (w t i / αt t) * (x t i - z i) ^ 2 / 2 := by ring
              linarith
            have hmono_coef : αt t / w t i ≤ αt (t - 1) / w (t - 1) i := by
              have hrm := hratio_mono t ht2 htT i
              have hw1 : 0 < w (t - 1) i := hw_pos (t - 1) (by omega) (by omega) i
              have hα1 : 0 < αt (t - 1) := hαt_pos (t - 1) (by omega)
              rw [div_le_div_iff₀ hwi hw1]
              rw [div_le_div_iff₀ hα1 hαp] at hrm
              linarith
            have hmono_term : αt t * ((m (t - 1) i) ^ 2 / w t i) ≤
                αt (t - 1) * ((m (t - 1) i) ^ 2 / w (t - 1) i) := by
              have h1 : (αt t / w t i) * (m (t - 1) i) ^ 2 ≤
                  (αt (t - 1) / w (t - 1) i) * (m (t - 1) i) ^ 2 :=
                mul_le_mul_of_nonneg_right hmono_coef (sq_nonneg _)
              linarith [show αt t * ((m (t - 1) i) ^ 2 / w t i) = (αt t / w t i) * (m (t - 1) i) ^ 2 by ring,
                show αt (t - 1) * ((m (t - 1) i) ^ 2 / w (t - 1) i) =
                  (αt (t - 1) / w (t - 1) i) * (m (t - 1) i) ^ 2 by ring]
            linarith
          rw [← Finset.sum_neg_distrib]
          calc ∑ i : Fin d, -(m (t - 1) i * (x t i - z i))
              ≤ ∑ i : Fin d,
                  ((1 / 2 : ℝ) * (αt (t - 1) * ((m (t - 1) i) ^ 2 / w (t - 1) i)) +
                   (1 / (2 * αt t)) * (w t i * (x t i - z i) ^ 2)) :=
                Finset.sum_le_sum (fun i _ => hterm_y i)
            _ = (1 / 2 : ℝ) * (αt (t - 1) * ∑ i : Fin d, (m (t - 1) i) ^ 2 / w (t - 1) i) +
                  (1 / (2 * αt t)) * Φ t (x t) := by
                simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      -- Combine hproj_ineq, hm_lin, hyoung
      have hden : 0 < 2 * αt t * (1 - β₁_seq t) := by positivity
      have hmain : 2 * αt t * (1 - β₁_seq t) * (∑ i : Fin d, g t i * (x t i - z i)) ≤
          (Φ t (x t) - Φ t (x (t + 1))) +
          (αt t) ^ 2 * (∑ i : Fin d, (m t i) ^ 2 / w t i) +
          2 * αt t * β₁_seq t *
            ((1 / 2 : ℝ) * (if t = 1 then 0 else αt (t - 1) * ∑ i : Fin d, (m (t - 1) i) ^ 2 / w (t - 1) i) +
             (1 / (2 * αt t)) * Φ t (x t)) := by
        have hstep1 : 2 * αt t * (1 - β₁_seq t) * (∑ i : Fin d, g t i * (x t i - z i)) ≤
            (Φ t (x t) - Φ t (x (t + 1))) +
            (αt t) ^ 2 * (∑ i : Fin d, (m t i) ^ 2 / w t i) +
            2 * αt t * β₁_seq t * (-(∑ i : Fin d, m (t - 1) i * (x t i - z i))) := by
          rw [hm_lin] at hproj_ineq
          linarith
        have hstep2 := mul_le_mul_of_nonneg_left hyoung (show 0 ≤ 2 * αt t * β₁_seq t by
          have hb0 := hb.1; positivity)
        linarith
      have hdiv := div_le_div_of_nonneg_right hmain (le_of_lt hden)
      rw [mul_div_cancel_left₀ _ (ne_of_gt hden)] at hdiv
      have hrhs_eq :
          ((Φ t (x t) - Φ t (x (t + 1))) +
            (αt t) ^ 2 * (∑ i : Fin d, (m t i) ^ 2 / w t i) +
            2 * αt t * β₁_seq t *
              ((1 / 2 : ℝ) * (if t = 1 then 0 else αt (t - 1) * ∑ i : Fin d, (m (t - 1) i) ^ 2 / w (t - 1) i) +
               (1 / (2 * αt t)) * Φ t (x t))) / (2 * αt t * (1 - β₁_seq t)) =
          (1 / (2 * αt t * (1 - β₁_seq t))) * (Φ t (x t) - Φ t (x (t + 1))) +
          (αt t / (2 * (1 - β₁_seq t))) * (∑ i : Fin d, (m t i) ^ 2 / w t i) +
          (β₁_seq t / (2 * (1 - β₁_seq t))) *
            (if t = 1 then 0 else αt (t - 1) * ∑ i : Fin d, (m (t - 1) i) ^ 2 / w (t - 1) i) +
          (β₁_seq t / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t) := by
        have hαne : αt t ≠ 0 := ne_of_gt hαp
        have h1bne : 1 - β₁_seq t ≠ 0 := ne_of_gt h1bt
        field_simp [hαne, h1bne]
        ring
      rwa [hrhs_eq] at hdiv
    -- Sum per-step bounds from t = 1 to T
    have hsum_conv :
        (∑ t ∈ Finset.Icc 1 T, f t (x t)) - (∑ t ∈ Finset.Icc 1 T, f t z) ≤
          ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, g t i * (x t i - z i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum ?_
      intro t ht
      have ht' := Finset.mem_Icc.mp ht
      have hstep := hrun.2.2.2.2 (t - 1) (by omega)
      have ht_eq : t - 1 + 1 = t := by omega
      have hgt : g t = grad_f t (x t) := by
        have := hstep.1; rwa [ht_eq] at this
      rw [hgt]
      exact convex_first_order (hconv_f t ht'.1 ht'.2)
        (hgrad_f t ht'.1 ht'.2 (x t) (hx_mem t ht'.1 (by omega)))
        (hx_mem t ht'.1 (by omega)) hzF
    -- Bound the momentum-squared terms using amsgrad_lemma2
    let Mterm : ℕ → ℝ := fun t => αt t * ∑ i : Fin d, (m t i) ^ 2 / w t i
    have hMnn : ∀ t : ℕ, 1 ≤ t → t ≤ T → 0 ≤ Mterm t := by
      intro t ht1 htT
      refine mul_nonneg (le_of_lt (hαt_pos t ht1)) ?_
      exact Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (le_of_lt (hw_pos t ht1 htT i)))
    have hsum_M :
        (∑ t ∈ Finset.Icc 1 T,
          ((αt t / (2 * (1 - β₁_seq t))) * (∑ i : Fin d, (m t i) ^ 2 / w t i) +
           (β₁_seq t / (2 * (1 - β₁_seq t))) *
             (if t = 1 then 0 else Mterm (t - 1)))) ≤ R3 := by
      have hpart1 :
          ∑ t ∈ Finset.Icc 1 T, (αt t / (2 * (1 - β₁_seq t))) * (∑ i : Fin d, (m t i) ^ 2 / w t i) ≤
            (1 / (2 * (1 - β₁))) * ∑ t ∈ Finset.Icc 1 T, Mterm t := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro t ht
        have ht' := Finset.mem_Icc.mp ht
        have hb := hβ1_seq t ht'.1 ht'.2
        have hinv : 1 / (2 * (1 - β₁_seq t)) ≤ 1 / (2 * (1 - β₁)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have heq : (αt t / (2 * (1 - β₁_seq t))) * (∑ i : Fin d, (m t i) ^ 2 / w t i) =
            (1 / (2 * (1 - β₁_seq t))) * Mterm t := by dsimp only [Mterm]; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right hinv (hMnn t ht'.1 ht'.2)
      have hpart2 :
          ∑ t ∈ Finset.Icc 1 T,
            (β₁_seq t / (2 * (1 - β₁_seq t))) * (if t = 1 then 0 else Mterm (t - 1)) ≤
            (1 / (2 * (1 - β₁))) * ∑ t ∈ Finset.Icc 1 T, Mterm t := by
        have h1 :
            ∑ t ∈ Finset.Icc 1 T,
              (β₁_seq t / (2 * (1 - β₁_seq t))) * (if t = 1 then 0 else Mterm (t - 1)) ≤
            ∑ t ∈ Finset.Icc 1 T,
              (1 / (2 * (1 - β₁))) * (if t = 1 then 0 else Mterm (t - 1)) := by
          refine Finset.sum_le_sum ?_
          intro t ht
          have ht' := Finset.mem_Icc.mp ht
          by_cases ht1 : t = 1
          · simp [ht1]
          · rw [if_neg ht1]
            have hb := hβ1_seq t ht'.1 ht'.2
            have hcoef : β₁_seq t / (2 * (1 - β₁_seq t)) ≤ 1 / (2 * (1 - β₁)) := by
              rw [div_le_div_iff₀ (by linarith) (by linarith)]
              nlinarith
            exact mul_le_mul_of_nonneg_right hcoef (hMnn (t - 1) (by omega) (by omega))
        have hshift :
            ∑ t ∈ Finset.Icc 1 T, (if t = 1 then (0 : ℝ) else Mterm (t - 1)) ≤
              ∑ t ∈ Finset.Icc 1 T, Mterm t := by
          have hsub : ∑ t ∈ Finset.Icc 1 T, (if t = 1 then (0 : ℝ) else Mterm (t - 1)) =
              ∑ s ∈ Finset.Icc 1 (T - 1), Mterm s := by
            have hset : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hset, Finset.sum_insert (by simp)]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
            · intro t1 ht1 t2 ht2 h; simp only [Finset.mem_Icc] at ht1 ht2; omega
            · intro s hs; simp only [Finset.mem_Icc] at hs
              exact ⟨s + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
            · intro t ht
              have hne : t ≠ 1 := by simp only [Finset.mem_Icc] at ht; omega
              simp [hne]
          rw [hsub]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
          · intro s hs _; have hs' := Finset.mem_Icc.mp hs; exact hMnn s hs'.1 hs'.2
        rw [← Finset.mul_sum] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hshift (by positivity))
      have hlem2 : ∑ t ∈ Finset.Icc 1 T, Mterm t ≤
          (α * Real.sqrt (1 + Real.log (T : ℝ))) /
            ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
            (∑ i : Fin d, Audit.A9083.gradCoordNorm g T i) :=
        amsgrad_lemma2 hT hα hβ1_0 hβ1_1 hβ2_0 hβ2_1 hβ1_seq hγ hrun
      have hcomb : (1 / (2 * (1 - β₁))) * (∑ t ∈ Finset.Icc 1 T, Mterm t) +
          (1 / (2 * (1 - β₁))) * (∑ t ∈ Finset.Icc 1 T, Mterm t) =
          (1 / (1 - β₁)) * (∑ t ∈ Finset.Icc 1 T, Mterm t) := by
        field_simp [ne_of_gt h1β1]
        ring
      have hR3_eq : (1 / (1 - β₁)) * ((α * Real.sqrt (1 + Real.log (T : ℝ))) /
            ((1 - β₁) * (1 - γ) * Real.sqrt (1 - β₂)) *
            (∑ i : Fin d, Audit.A9083.gradCoordNorm g T i)) = R3 := by
        dsimp only [R3]
        have hs1b2 : Real.sqrt (1 - β₂) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1β2)
        field_simp [ne_of_gt h1β1, ne_of_gt h1γ, hs1b2]
      rw [Finset.sum_add_distrib]
      have hmul := mul_le_mul_of_nonneg_left hlem2 (show 0 ≤ 1 / (1 - β₁) by positivity)
      rw [hR3_eq] at hmul
      linarith
    -- Bound the distance / telescoping terms by R1 + R2
    have hsum_dist :
        ∑ t ∈ Finset.Icc 1 T,
          ((1 / (2 * αt t * (1 - β₁_seq t))) * (Φ t (x t) - Φ t (x (t + 1))) +
           (β₁_seq t / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t)) ≤ R1 + R2 := by
      -- Drop the nonneg final term Φ T (x (T+1)) and pair t with t-1
      have hrearr :
          ∑ t ∈ Finset.Icc 1 T, (1 / (2 * αt t * (1 - β₁_seq t))) * (Φ t (x t) - Φ t (x (t + 1))) ≤
            (1 / (2 * αt 1 * (1 - β₁_seq 1))) * Φ 1 (x 1) +
            ∑ t ∈ Finset.Icc 2 T,
              ((1 / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t) -
               (1 / (2 * αt (t - 1) * (1 - β₁_seq (t - 1)))) * Φ (t - 1) (x t)) := by
        have hpos_end : 0 ≤ (1 / (2 * αt T * (1 - β₁_seq T))) * Φ T (x (T + 1)) := by
          have hbT := hβ1_seq T hT (le_refl T)
          have h1bT : 0 < 1 - β₁_seq T := by linarith [hbT.2, hβ1_1]
          have hαT := hαt_pos T hT
          have hΦnn : 0 ≤ Φ T (x (T + 1)) :=
            Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hw_pos T hT (le_refl T) i)) (sq_nonneg _))
          exact mul_nonneg (by positivity) hΦnn
        have hid :
            ∑ t ∈ Finset.Icc 1 T, (1 / (2 * αt t * (1 - β₁_seq t))) * (Φ t (x t) - Φ t (x (t + 1))) +
              (1 / (2 * αt T * (1 - β₁_seq T))) * Φ T (x (T + 1)) =
            (1 / (2 * αt 1 * (1 - β₁_seq 1))) * Φ 1 (x 1) +
            ∑ t ∈ Finset.Icc 2 T,
              ((1 / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t) -
               (1 / (2 * αt (t - 1) * (1 - β₁_seq (t - 1)))) * Φ (t - 1) (x t)) := by
          let a : ℕ → ℝ := fun t => (1 / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t)
          let b : ℕ → ℝ := fun t => (1 / (2 * αt t * (1 - β₁_seq t))) * Φ t (x (t + 1))
          have hrew : ∀ t : ℕ,
              (1 / (2 * αt t * (1 - β₁_seq t))) * (Φ t (x t) - Φ t (x (t + 1))) = a t - b t := by
            intro t; dsimp only [a, b]; ring
          simp_rw [hrew, Finset.sum_sub_distrib]
          have ha_split : ∑ t ∈ Finset.Icc 1 T, a t = a 1 + ∑ t ∈ Finset.Icc 2 T, a t := by
            have hset : Finset.Icc 1 T = insert 1 (Finset.Icc 2 T) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hset, Finset.sum_insert (by simp)]
          have hb_split : ∑ t ∈ Finset.Icc 1 T, b t =
              (∑ t ∈ Finset.Icc 1 (T - 1), b t) + b T := by
            have hset : Finset.Icc 1 T = insert T (Finset.Icc 1 (T - 1)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hset, Finset.sum_insert (by simp; omega), add_comm]
          have hb_shift : ∑ t ∈ Finset.Icc 1 (T - 1), b t =
              ∑ t ∈ Finset.Icc 2 T, (1 / (2 * αt (t - 1) * (1 - β₁_seq (t - 1)))) * Φ (t - 1) (x t) := by
            refine Finset.sum_bij (fun t _ => t + 1) ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
            · intro t1 _ t2 _ h; omega
            · intro t ht; simp only [Finset.mem_Icc] at ht
              exact ⟨t - 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
            · intro t _; simp [b]
          rw [ha_split, hb_split, hb_shift]
          ring
        linarith
      -- Bound each t ∈ [2, T] paired difference
      have hpair_le : ∀ t ∈ Finset.Icc 2 T,
          ((1 / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t) -
           (1 / (2 * αt (t - 1) * (1 - β₁_seq (t - 1)))) * Φ (t - 1) (x t)) ≤
          (D_inf ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, (w t i / αt t - w (t - 1) i / αt (t - 1))) +
          (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) * (∑ i : Fin d, β₁_seq t * w t i / αt t) := by
        intro t ht
        have ht' := Finset.mem_Icc.mp ht
        have hbt := hβ1_seq t (by omega) ht'.2
        have hbt1 := hβ1_seq (t - 1) (by omega) (by omega)
        have hαt_p := hαt_pos t (by omega)
        have hαt1_p := hαt_pos (t - 1) (by omega)
        have h1bt : 0 < 1 - β₁_seq t := by linarith
        have h1bt1 : 0 < 1 - β₁_seq (t - 1) := by linarith
        have hΦ_diff : 0 ≤ Φ t (x t) / αt t - Φ (t - 1) (x t) / αt (t - 1) := by
          simp only [Φ, Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_nonneg ?_
          intro i _
          have hr := hratio_mono t ht'.1 ht'.2 i
          have hrew : w t i * (x t i - z i) ^ 2 / αt t -
              w (t - 1) i * (x t i - z i) ^ 2 / αt (t - 1) =
              (w t i / αt t - w (t - 1) i / αt (t - 1)) * (x t i - z i) ^ 2 := by ring
          rw [hrew]
          exact mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg _)
        have hsplit_t :
            (1 / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t) -
            (1 / (2 * αt (t - 1) * (1 - β₁_seq (t - 1)))) * Φ (t - 1) (x t) =
            (1 / (2 * (1 - β₁_seq (t - 1)))) * (Φ t (x t) / αt t - Φ (t - 1) (x t) / αt (t - 1)) +
            ((1 / (2 * (1 - β₁_seq t))) - (1 / (2 * (1 - β₁_seq (t - 1))))) * (Φ t (x t) / αt t) := by
          field_simp [ne_of_gt hαt_p, ne_of_gt hαt1_p, ne_of_gt h1bt, ne_of_gt h1bt1]
          ring
        rw [hsplit_t]
        have hA : (1 / (2 * (1 - β₁_seq (t - 1)))) * (Φ t (x t) / αt t - Φ (t - 1) (x t) / αt (t - 1)) ≤
            (D_inf ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, (w t i / αt t - w (t - 1) i / αt (t - 1))) := by
          have hc : 1 / (2 * (1 - β₁_seq (t - 1))) ≤ 1 / (2 * (1 - β₁)) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have hΦ_le : Φ t (x t) / αt t - Φ (t - 1) (x t) / αt (t - 1) ≤
              D_inf ^ 2 * ∑ i : Fin d, (w t i / αt t - w (t - 1) i / αt (t - 1)) := by
            simp only [Φ, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_le_sum ?_
            intro i _
            have hdx : (x t i - z i) ^ 2 ≤ D_inf ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hdiam.2 (x t) (hx_mem t (by omega) (by omega)) z hzF i) 2
            have hr := sub_nonneg.mpr (hratio_mono t ht'.1 ht'.2 i)
            have hrew : w t i * (x t i - z i) ^ 2 / αt t -
                w (t - 1) i * (x t i - z i) ^ 2 / αt (t - 1) =
                (w t i / αt t - w (t - 1) i / αt (t - 1)) * (x t i - z i) ^ 2 := by ring
            rw [hrew]
            nlinarith
          have h1 := mul_le_mul_of_nonneg_right hc hΦ_diff
          have h2 := mul_le_mul_of_nonneg_left hΦ_le (show 0 ≤ 1 / (2 * (1 - β₁)) by positivity)
          linarith [show (1 / (2 * (1 - β₁))) * (D_inf ^ 2 * ∑ i : Fin d, (w t i / αt t - w (t - 1) i / αt (t - 1))) =
            (D_inf ^ 2 / (2 * (1 - β₁))) * ∑ i : Fin d, (w t i / αt t - w (t - 1) i / αt (t - 1)) by ring]
        have hB : ((1 / (2 * (1 - β₁_seq t))) - (1 / (2 * (1 - β₁_seq (t - 1))))) * (Φ t (x t) / αt t) ≤
            (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) * (∑ i : Fin d, β₁_seq t * w t i / αt t) := by
          have hcoef : (1 / (2 * (1 - β₁_seq t))) - (1 / (2 * (1 - β₁_seq (t - 1)))) ≤
              β₁_seq t / (2 * (1 - β₁) ^ 2) := by
            have hsub : (1 / (2 * (1 - β₁_seq t))) - (1 / (2 * (1 - β₁_seq (t - 1)))) =
                (β₁_seq t - β₁_seq (t - 1)) / (2 * (1 - β₁_seq t) * (1 - β₁_seq (t - 1))) := by
              field_simp [ne_of_gt h1bt, ne_of_gt h1bt1]; ring
            rw [hsub]
            have hnum : β₁_seq t - β₁_seq (t - 1) ≤ β₁_seq t := by linarith
            have hden_pos : 0 < 2 * (1 - β₁_seq t) * (1 - β₁_seq (t - 1)) := by positivity
            have hden_ge : 2 * (1 - β₁) ^ 2 ≤ 2 * (1 - β₁_seq t) * (1 - β₁_seq (t - 1)) := by
              nlinarith [hbt.2, hbt1.2]
            calc (β₁_seq t - β₁_seq (t - 1)) / (2 * (1 - β₁_seq t) * (1 - β₁_seq (t - 1)))
                ≤ β₁_seq t / (2 * (1 - β₁_seq t) * (1 - β₁_seq (t - 1))) :=
                  div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
              _ ≤ β₁_seq t / (2 * (1 - β₁) ^ 2) :=
                  div_le_div_of_nonneg_left hbt.1 (by positivity) hden_ge
          have hΦnn : 0 ≤ Φ t (x t) / αt t :=
            div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hw_pos t (by omega) ht'.2 i)) (sq_nonneg _)))
              (le_of_lt hαt_p)
          have hΦD : Φ t (x t) / αt t ≤ D_inf ^ 2 * ∑ i : Fin d, w t i / αt t := by
            simp only [Φ, Finset.sum_div, Finset.mul_sum]
            refine Finset.sum_le_sum ?_
            intro i _
            have hdx : (x t i - z i) ^ 2 ≤ D_inf ^ 2 := by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hdiam.2 (x t) (hx_mem t (by omega) (by omega)) z hzF i) 2
            have hwi := le_of_lt (div_pos (hw_pos t (by omega) ht'.2 i) hαt_p)
            have hrew : w t i * (x t i - z i) ^ 2 / αt t = (w t i / αt t) * (x t i - z i) ^ 2 := by ring
            rw [hrew]
            nlinarith
          have heq_r : (β₁_seq t / (2 * (1 - β₁) ^ 2)) * (D_inf ^ 2 * ∑ i : Fin d, w t i / αt t) =
              (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) * ∑ i : Fin d, β₁_seq t * w t i / αt t := by
            rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro i _; ring
          calc ((1 / (2 * (1 - β₁_seq t))) - (1 / (2 * (1 - β₁_seq (t - 1))))) * (Φ t (x t) / αt t)
              ≤ (β₁_seq t / (2 * (1 - β₁) ^ 2)) * (Φ t (x t) / αt t) :=
                mul_le_mul_of_nonneg_right hcoef hΦnn
            _ ≤ (β₁_seq t / (2 * (1 - β₁) ^ 2)) * (D_inf ^ 2 * ∑ i : Fin d, w t i / αt t) :=
                mul_le_mul_of_nonneg_left hΦD (div_nonneg hbt.1 (by positivity))
            _ = (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) * ∑ i : Fin d, β₁_seq t * w t i / αt t := heq_r
        linarith
      -- Bound initial term t = 1
      have hinit_le : (1 / (2 * αt 1 * (1 - β₁_seq 1))) * Φ 1 (x 1) ≤
          (D_inf ^ 2 / (2 * (1 - β₁))) * ∑ i : Fin d, w 1 i / αt 1 := by
        rw [hβ1_one]
        have hΦD : Φ 1 (x 1) / αt 1 ≤ D_inf ^ 2 * ∑ i : Fin d, w 1 i / αt 1 := by
          simp only [Φ, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_le_sum ?_
          intro i _
          have hdx : (x 1 i - z i) ^ 2 ≤ D_inf ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdiam.2 (x 1) (hx_mem 1 (by omega) (by omega)) z hzF i) 2
          have hwi := le_of_lt (div_pos (hw_pos 1 (by omega) hT i) (hαt_pos 1 (by omega)))
          have hrew : w 1 i * (x 1 i - z i) ^ 2 / αt 1 = (w 1 i / αt 1) * (x 1 i - z i) ^ 2 := by ring
          rw [hrew]
          nlinarith
        have hrew1 : (1 / (2 * αt 1 * (1 - β₁))) * Φ 1 (x 1) = (1 / (2 * (1 - β₁))) * (Φ 1 (x 1) / αt 1) := by
          field_simp [ne_of_gt (hαt_pos 1 (by omega)), ne_of_gt h1β1]
        rw [hrew1]
        have h1 := mul_le_mul_of_nonneg_left hΦD (show 0 ≤ 1 / (2 * (1 - β₁)) by positivity)
        linarith [show (1 / (2 * (1 - β₁))) * (D_inf ^ 2 * ∑ i : Fin d, w 1 i / αt 1) =
          (D_inf ^ 2 / (2 * (1 - β₁))) * ∑ i : Fin d, w 1 i / αt 1 by ring]
      -- Telescope the (w t i / αt t) sum
      have htelescope :
          (∑ i : Fin d, w 1 i / αt 1) +
            ∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d, (w t i / αt t - w (t - 1) i / αt (t - 1)) =
          ∑ i : Fin d, w T i / αt T := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro i _
        have htel_i : ∀ N : ℕ, 1 ≤ N →
            w 1 i / αt 1 + ∑ t ∈ Finset.Icc 2 N, (w t i / αt t - w (t - 1) i / αt (t - 1)) =
              w N i / αt N := by
          intro N hN
          induction N with
          | zero => omega
          | succ k ih =>
            by_cases hk : k = 0
            · subst hk; simp
            · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
              have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hsplit, Finset.sum_insert (by simp)]
              have ih' := ih hk1
              simp only [Nat.add_sub_cancel]
              linarith
        exact htel_i T hT
      -- Bound the extra β₁_seq t / (2 αt t (1 - β₁_seq t)) * Φ t (x t) sum
      have hextra_le :
          ∑ t ∈ Finset.Icc 1 T, (β₁_seq t / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t) ≤
            (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) *
              ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, β₁_seq t * w t i / αt t := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro t ht
        have ht' := Finset.mem_Icc.mp ht
        have hbt := hβ1_seq t ht'.1 ht'.2
        have hαt_p := hαt_pos t ht'.1
        have hΦD : Φ t (x t) / αt t ≤ D_inf ^ 2 * ∑ i : Fin d, w t i / αt t := by
          simp only [Φ, Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_le_sum ?_
          intro i _
          have hdx : (x t i - z i) ^ 2 ≤ D_inf ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hdiam.2 (x t) (hx_mem t ht'.1 (by omega)) z hzF i) 2
          have hwi := le_of_lt (div_pos (hw_pos t ht'.1 ht'.2 i) hαt_p)
          have hrew : w t i * (x t i - z i) ^ 2 / αt t = (w t i / αt t) * (x t i - z i) ^ 2 := by ring
          rw [hrew]
          nlinarith
        have hcoef : β₁_seq t / (2 * (1 - β₁_seq t)) ≤ β₁_seq t / (2 * (1 - β₁) ^ 2) := by
          have hden_ge : 2 * (1 - β₁) ^ 2 ≤ 2 * (1 - β₁_seq t) := by nlinarith [hbt.2]
          exact div_le_div_of_nonneg_left hbt.1 (by positivity) hden_ge
        have hΦnn : 0 ≤ Φ t (x t) / αt t :=
          div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (hw_pos t ht'.1 ht'.2 i)) (sq_nonneg _)))
            (le_of_lt hαt_p)
        have hrew : (β₁_seq t / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t) =
            (β₁_seq t / (2 * (1 - β₁_seq t))) * (Φ t (x t) / αt t) := by
          have h1bt : 0 < 1 - β₁_seq t := by linarith [hbt.2, hβ1_1]
          field_simp [ne_of_gt hαt_p, ne_of_gt h1bt]
        rw [hrew]
        have heq_r : (β₁_seq t / (2 * (1 - β₁) ^ 2)) * (D_inf ^ 2 * ∑ i : Fin d, w t i / αt t) =
            (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) * ∑ i : Fin d, β₁_seq t * w t i / αt t := by
          rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _; ring
        calc (β₁_seq t / (2 * (1 - β₁_seq t))) * (Φ t (x t) / αt t)
            ≤ (β₁_seq t / (2 * (1 - β₁) ^ 2)) * (Φ t (x t) / αt t) :=
              mul_le_mul_of_nonneg_right hcoef hΦnn
          _ ≤ (β₁_seq t / (2 * (1 - β₁) ^ 2)) * (D_inf ^ 2 * ∑ i : Fin d, w t i / αt t) :=
              mul_le_mul_of_nonneg_left hΦD (div_nonneg hbt.1 (by positivity))
          _ = (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) * ∑ i : Fin d, β₁_seq t * w t i / αt t := heq_r
      -- Bound the Icc 2 T part of R2 by full Icc 1 T
      have hR2_sub :
          ∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d, β₁_seq t * w t i / αt t ≤
            ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, β₁_seq t * w t i / αt t := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
        · intro t ht _
          have ht' := Finset.mem_Icc.mp ht
          have hbt := hβ1_seq t ht'.1 ht'.2
          exact Finset.sum_nonneg (fun i _ =>
            div_nonneg (mul_nonneg hbt.1 (le_of_lt (hw_pos t ht'.1 ht'.2 i))) (le_of_lt (hαt_pos t ht'.1)))
      have hsum_pair := Finset.sum_le_sum hpair_le
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_pair
      have hR1_half : (D_inf ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, w T i / αt T) ≤ R1 := by
        have hrew : (D_inf ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, w T i / αt T) = R1 / 2 := by
          dsimp only [R1, w, αt]
          have hdiv : ∀ i : Fin d, Real.sqrt (v_hat T i) / (α / Real.sqrt (T : ℝ)) =
              (Real.sqrt (T : ℝ) / α) * Real.sqrt (v_hat T i) := by
            intro i; rw [div_div_eq_mul_div]; ring
          simp_rw [hdiv, ← Finset.mul_sum]
          field_simp [ne_of_gt hα, ne_of_gt h1β1]
        have hR1_nn : 0 ≤ R1 := by
          dsimp only [R1]
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _))
        linarith
      rw [Finset.sum_add_distrib]
      have hA_comb :
          (D_inf ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, w 1 i / αt 1) +
            (D_inf ^ 2 / (2 * (1 - β₁))) *
              ∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d, (w t i / αt t - w (t - 1) i / αt (t - 1)) =
          (D_inf ^ 2 / (2 * (1 - β₁))) * (∑ i : Fin d, w T i / αt T) := by
        rw [← mul_add, htelescope]
      have hR2_comb :
          (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) *
              (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, β₁_seq t * w t i / αt t) +
            (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) *
              (∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, β₁_seq t * w t i / αt t) = R2 := by
        dsimp only [R2, w, αt]
        field_simp [ne_of_gt h1β1]
        ring
      have hB_le :
          (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) *
            ∑ t ∈ Finset.Icc 2 T, ∑ i : Fin d, β₁_seq t * w t i / αt t ≤
          (D_inf ^ 2 / (2 * (1 - β₁) ^ 2)) *
            ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, β₁_seq t * w t i / αt t :=
        mul_le_mul_of_nonneg_left hR2_sub (by positivity)
      linarith
    -- Put hsum_conv, hstep_inner, hsum_M, hsum_dist together
    have hsum_all :
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, g t i * (x t i - z i) ≤
          (∑ t ∈ Finset.Icc 1 T,
            ((1 / (2 * αt t * (1 - β₁_seq t))) * (Φ t (x t) - Φ t (x (t + 1))) +
             (β₁_seq t / (2 * αt t * (1 - β₁_seq t))) * Φ t (x t))) +
          (∑ t ∈ Finset.Icc 1 T,
            ((αt t / (2 * (1 - β₁_seq t))) * (∑ i : Fin d, (m t i) ^ 2 / w t i) +
             (β₁_seq t / (2 * (1 - β₁_seq t))) *
               (if t = 1 then 0 else Mterm (t - 1)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum ?_
      intro t ht
      have ht' := Finset.mem_Icc.mp ht
      have hs := hstep_inner t ht'.1 ht'.2
      linarith
    linarith
  -- Deduce regret ≤ R1 + R2 + R3 from hbound_z
  change Audit.A9083.regret f x F T ≤ R1 + R2 + R3
  unfold Audit.A9083.regret
  have hle_inf : (∑ t ∈ Finset.Icc 1 T, f t (x t)) - (R1 + R2 + R3) ≤
      sInf ((fun y => ∑ t ∈ Finset.Icc 1 T, f t y) '' F) := by
    refine le_csInf (hFne.image _) ?_
    rintro _ ⟨z, hzF, rfl⟩
    linarith [hbound_z z hzF]
  linarith

end Sub.S10654
