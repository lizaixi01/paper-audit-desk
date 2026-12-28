import Mathlib
import Audit.A9083

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10650

open scoped BigOperators

private def adamBox : Set (Fin 1 → ℝ) :=
  {x | -1 ≤ x 0 ∧ x 0 ≤ 1}

private def adamCoeff (s : ℝ) (t : ℕ) : ℝ :=
  if t % 3 = 1 then 3 * s else -s

private noncomputable def adamV (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 / 100 : ℝ) * adamV s t + (99 / 100 : ℝ) * (adamCoeff s (t + 1)) ^ 2

private noncomputable def adamX (s ε : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | t + 2 =>
      max (-1) (min 1 (adamX s ε (t + 1) -
        ((1 / 2 : ℝ) / Real.sqrt ((t + 1 : ℕ) : ℝ)) * adamCoeff s (t + 1) /
          Real.sqrt (adamV s (t + 1) + ε)))

private lemma adamV_bounds {s : ℝ} (hs : 1 ≤ s) (t : ℕ) :
    0 ≤ adamV s t ∧ adamV s t ≤ 9 * s ^ 2 := by
  induction t with
  | zero =>
    constructor
    · simp [adamV]
    · simp only [adamV]; positivity
  | succ k ih =>
    have hc : (adamCoeff s (k + 1)) ^ 2 ≤ 9 * s ^ 2 := by
      unfold adamCoeff
      split_ifs
      · nlinarith
      · nlinarith [sq_nonneg s]
    have hcnn : 0 ≤ (adamCoeff s (k + 1)) ^ 2 := sq_nonneg _
    simp only [adamV]
    constructor <;> nlinarith [ih.1, ih.2, hc, hcnn]

private lemma adamV_pos {s ε : ℝ} (hs : 1 ≤ s) (hε : 0 ≤ ε) (t : ℕ) :
    0 < adamV s (t + 1) + ε := by
  have hnn := (adamV_bounds hs t).1
  have hc : s ^ 2 ≤ (adamCoeff s (t + 1)) ^ 2 := by
    unfold adamCoeff
    split_ifs <;> nlinarith [sq_nonneg s]
  have hs2 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  simp only [adamV]
  nlinarith

private lemma isWeightedProj_clamp (w : Fin 1 → ℝ) (hw : 0 < w 0) (y : Fin 1 → ℝ) :
    Audit.A9083.IsWeightedProj adamBox w y (fun _ => max (-1) (min 1 (y 0))) := by
  constructor
  · simp only [adamBox, Set.mem_setOf_eq]
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_left _ _)
  · intro x hx
    simp only [adamBox, Set.mem_setOf_eq] at hx
    simp only [Fin.sum_univ_one]
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hw)
    by_cases h1 : y 0 < -1
    · have hmin : min 1 (y 0) = y 0 := min_eq_right (by linarith)
      have hmax : max (-1) (min 1 (y 0)) = -1 := by rw [hmin]; exact max_eq_left (by linarith)
      rw [hmax]
      nlinarith [hx.1]
    · push_neg at h1
      by_cases h2 : y 0 ≤ 1
      · have hmin : min 1 (y 0) = y 0 := min_eq_right h2
        have hmax : max (-1) (min 1 (y 0)) = y 0 := by rw [hmin]; exact max_eq_right h1
        rw [hmax]
        nlinarith [sq_nonneg (x 0 - y 0)]
      · push_neg at h2
        have hmin : min 1 (y 0) = 1 := min_eq_left (le_of_lt h2)
        have hmax : max (-1) (min 1 (y 0)) = 1 := by rw [hmin]; norm_num
        rw [hmax]
        nlinarith [hx.2]

private lemma adamX_cycle {s ε : ℝ} (hs : 1 ≤ s) (hε0 : 0 ≤ ε) (hεs : ε ≤ s ^ 2 / 100) :
    ∀ k : ℕ,
      adamX s ε (3 * k + 1) = 1 ∧
      0 ≤ adamX s ε (3 * k + 2) ∧ adamX s ε (3 * k + 2) ≤ 1 ∧
      0 ≤ adamX s ε (3 * k + 3) ∧ adamX s ε (3 * k + 3) ≤ 1 := by
  have hspos : 0 < s := by linarith
  have hstep_cycle : ∀ k : ℕ, adamX s ε (3 * k + 1) = 1 →
      0 ≤ adamX s ε (3 * k + 2) ∧ adamX s ε (3 * k + 2) ≤ 1 ∧
      0 ≤ adamX s ε (3 * k + 3) ∧ adamX s ε (3 * k + 3) ≤ 1 ∧
      adamX s ε (3 * (k + 1) + 1) = 1 := by
    intro k hk1
    let n1 : ℝ := ((3 * k + 1 : ℕ) : ℝ)
    let n2 : ℝ := ((3 * k + 2 : ℕ) : ℝ)
    let n3 : ℝ := ((3 * k + 3 : ℕ) : ℝ)
    have hn1_ge : (1 : ℝ) ≤ n1 := by
      dsimp only [n1]
      exact_mod_cast (by omega : 1 ≤ 3 * k + 1)
    have hn1_pos : 0 < n1 := by linarith
    have hn2_pos : 0 < n2 := by
      dsimp only [n2]
      exact_mod_cast (by omega : 0 < 3 * k + 2)
    have hn3_pos : 0 < n3 := by
      dsimp only [n3]
      exact_mod_cast (by omega : 0 < 3 * k + 3)
    have hsn1_ge : (1 : ℝ) ≤ Real.sqrt n1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1_ge
    have hsn1_pos : 0 < Real.sqrt n1 := Real.sqrt_pos.mpr hn1_pos
    have hsn2_pos : 0 < Real.sqrt n2 := Real.sqrt_pos.mpr hn2_pos
    have hsn3_pos : 0 < Real.sqrt n3 := Real.sqrt_pos.mpr hn3_pos
    have hc1 : adamCoeff s (3 * k + 1) = 3 * s := by
      unfold adamCoeff; rw [if_pos (by omega)]
    have hc2 : adamCoeff s (3 * k + 2) = -s := by
      unfold adamCoeff; rw [if_neg (by omega)]
    have hc3 : adamCoeff s (3 * k + 3) = -s := by
      unfold adamCoeff; rw [if_neg (by omega)]
    let d1 : ℝ := ((1 / 2 : ℝ) / Real.sqrt n1) * (3 * s) / Real.sqrt (adamV s (3 * k + 1) + ε)
    let d2 : ℝ := ((1 / 2 : ℝ) / Real.sqrt n2) * s / Real.sqrt (adamV s (3 * k + 2) + ε)
    let d3 : ℝ := ((1 / 2 : ℝ) / Real.sqrt n3) * s / Real.sqrt (adamV s (3 * k + 3) + ε)
    have hsv1_pos : 0 < Real.sqrt (adamV s (3 * k + 1) + ε) :=
      Real.sqrt_pos.mpr (adamV_pos hs hε0 (3 * k))
    have hsv2_pos : 0 < Real.sqrt (adamV s (3 * k + 2) + ε) :=
      Real.sqrt_pos.mpr (adamV_pos hs hε0 (3 * k + 1))
    have hsv3_pos : 0 < Real.sqrt (adamV s (3 * k + 3) + ε) :=
      Real.sqrt_pos.mpr (adamV_pos hs hε0 (3 * k + 2))
    have hsv1_ge : (29 / 10 : ℝ) * s ≤ Real.sqrt (adamV s (3 * k + 1) + ε) := by
      have hv1 : ((29 / 10 : ℝ) * s) ^ 2 ≤ adamV s (3 * k + 1) + ε := by
        have hnn := (adamV_bounds hs (3 * k)).1
        have hdef : adamV s (3 * k + 1) =
            (1 / 100 : ℝ) * adamV s (3 * k) + (99 / 100 : ℝ) * (adamCoeff s (3 * k + 1)) ^ 2 := rfl
        rw [hdef, hc1]
        nlinarith [sq_nonneg s]
      calc (29 / 10 : ℝ) * s = Real.sqrt (((29 / 10 : ℝ) * s) ^ 2) :=
            (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (adamV s (3 * k + 1) + ε) := Real.sqrt_le_sqrt hv1
    have hsv2_le : Real.sqrt (adamV s (3 * k + 2) + ε) ≤ (11 / 10 : ℝ) * s := by
      have hv2 : adamV s (3 * k + 2) + ε ≤ ((11 / 10 : ℝ) * s) ^ 2 := by
        have hub := (adamV_bounds hs (3 * k + 1)).2
        have hdef : adamV s (3 * k + 2) =
            (1 / 100 : ℝ) * adamV s (3 * k + 1) + (99 / 100 : ℝ) * (adamCoeff s (3 * k + 2)) ^ 2 := rfl
        rw [hdef, hc2]
        nlinarith [sq_nonneg s]
      calc Real.sqrt (adamV s (3 * k + 2) + ε) ≤ Real.sqrt (((11 / 10 : ℝ) * s) ^ 2) :=
            Real.sqrt_le_sqrt hv2
        _ = (11 / 10 : ℝ) * s := Real.sqrt_sq (by linarith)
    have hsv3_le : Real.sqrt (adamV s (3 * k + 3) + ε) ≤ (11 / 10 : ℝ) * s := by
      have hv3 : adamV s (3 * k + 3) + ε ≤ ((11 / 10 : ℝ) * s) ^ 2 := by
        have hub := (adamV_bounds hs (3 * k + 2)).2
        have hdef : adamV s (3 * k + 3) =
            (1 / 100 : ℝ) * adamV s (3 * k + 2) + (99 / 100 : ℝ) * (adamCoeff s (3 * k + 3)) ^ 2 := rfl
        rw [hdef, hc3]
        nlinarith [sq_nonneg s]
      calc Real.sqrt (adamV s (3 * k + 3) + ε) ≤ Real.sqrt (((11 / 10 : ℝ) * s) ^ 2) :=
            Real.sqrt_le_sqrt hv3
        _ = (11 / 10 : ℝ) * s := Real.sqrt_sq (by linarith)
    have hd1_pos : 0 < d1 := by positivity
    have hd2_pos : 0 < d2 := by positivity
    have hd3_pos : 0 < d3 := by positivity
    have hd1_le : d1 ≤ (15 / 29 : ℝ) / Real.sqrt n1 := by
      dsimp only [d1]
      rw [div_le_iff₀ hsv1_pos]
      have h1 : (15 / 29 : ℝ) / Real.sqrt n1 * ((29 / 10 : ℝ) * s) =
          (1 / 2 : ℝ) / Real.sqrt n1 * (3 * s) := by ring
      rw [← h1]
      exact mul_le_mul_of_nonneg_left hsv1_ge (by positivity)
    have hd1_lt_one : d1 ≤ 1 := by
      have h1 : (15 / 29 : ℝ) / Real.sqrt n1 ≤ 15 / 29 := by
        rw [div_le_iff₀ hsn1_pos]; nlinarith
      linarith
    have hsn2_le : Real.sqrt n2 ≤ (3 / 2 : ℝ) * Real.sqrt n1 := by
      have hn2_le : n2 ≤ ((3 / 2 : ℝ) * Real.sqrt n1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hn1_pos)]
        have : n2 = n1 + 1 := by dsimp [n1, n2]; push_cast; ring
        linarith
      calc Real.sqrt n2 ≤ Real.sqrt (((3 / 2 : ℝ) * Real.sqrt n1) ^ 2) := Real.sqrt_le_sqrt hn2_le
        _ = (3 / 2 : ℝ) * Real.sqrt n1 := Real.sqrt_sq (by positivity)
    have hsn3_le : Real.sqrt n3 ≤ (9 / 5 : ℝ) * Real.sqrt n1 := by
      have hn3_le : n3 ≤ ((9 / 5 : ℝ) * Real.sqrt n1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hn1_pos)]
        have : n3 = n1 + 2 := by dsimp [n1, n3]; push_cast; ring
        linarith
      calc Real.sqrt n3 ≤ Real.sqrt (((9 / 5 : ℝ) * Real.sqrt n1) ^ 2) := Real.sqrt_le_sqrt hn3_le
        _ = (9 / 5 : ℝ) * Real.sqrt n1 := Real.sqrt_sq (by positivity)
    have hd2_ge : (10 / 33 : ℝ) / Real.sqrt n1 ≤ d2 := by
      dsimp only [d2]
      rw [le_div_iff₀ hsv2_pos]
      have h1 : (10 / 33 : ℝ) / Real.sqrt n1 * Real.sqrt (adamV s (3 * k + 2) + ε) ≤
          (10 / 33 : ℝ) / Real.sqrt n1 * ((11 / 10 : ℝ) * s) :=
        mul_le_mul_of_nonneg_left hsv2_le (by positivity)
      have h2 : (10 / 33 : ℝ) / Real.sqrt n1 * ((11 / 10 : ℝ) * s) =
          (1 / 3 : ℝ) * s / Real.sqrt n1 := by ring
      have h3 : (1 / 3 : ℝ) * s / Real.sqrt n1 ≤ (1 / 2 : ℝ) / Real.sqrt n2 * s := by
        have h3a : (1 / 3 : ℝ) / Real.sqrt n1 ≤ (1 / 2 : ℝ) / Real.sqrt n2 := by
          rw [div_le_div_iff₀ hsn1_pos hsn2_pos]
          linarith [hsn2_le]
        have := mul_le_mul_of_nonneg_right h3a (le_of_lt hspos)
        linarith [show (1 / 3 : ℝ) / Real.sqrt n1 * s = (1 / 3 : ℝ) * s / Real.sqrt n1 by ring]
      linarith
    have hd3_ge : (25 / 99 : ℝ) / Real.sqrt n1 ≤ d3 := by
      dsimp only [d3]
      rw [le_div_iff₀ hsv3_pos]
      have h1 : (25 / 99 : ℝ) / Real.sqrt n1 * Real.sqrt (adamV s (3 * k + 3) + ε) ≤
          (25 / 99 : ℝ) / Real.sqrt n1 * ((11 / 10 : ℝ) * s) :=
        mul_le_mul_of_nonneg_left hsv3_le (by positivity)
      have h2 : (25 / 99 : ℝ) / Real.sqrt n1 * ((11 / 10 : ℝ) * s) =
          (5 / 18 : ℝ) * s / Real.sqrt n1 := by ring
      have h3 : (5 / 18 : ℝ) * s / Real.sqrt n1 ≤ (1 / 2 : ℝ) / Real.sqrt n3 * s := by
        have h3a : (5 / 18 : ℝ) / Real.sqrt n1 ≤ (1 / 2 : ℝ) / Real.sqrt n3 := by
          rw [div_le_div_iff₀ hsn1_pos hsn3_pos]
          linarith [hsn3_le]
        have := mul_le_mul_of_nonneg_right h3a (le_of_lt hspos)
        linarith [show (5 / 18 : ℝ) / Real.sqrt n1 * s = (5 / 18 : ℝ) * s / Real.sqrt n1 by ring]
      linarith
    have hd_sum : d1 ≤ d2 + d3 := by
      have hfrac : (15 / 29 : ℝ) / Real.sqrt n1 ≤ (10 / 33 : ℝ) / Real.sqrt n1 + (25 / 99 : ℝ) / Real.sqrt n1 := by
        have hnum : (15 / 29 : ℝ) ≤ 10 / 33 + 25 / 99 := by norm_num
        rw [← add_div]
        exact div_le_div_of_nonneg_right hnum (le_of_lt hsn1_pos)
      linarith
    have hx2 : adamX s ε (3 * k + 2) = 1 - d1 := by
      have hdef : adamX s ε (3 * k + 2) =
          max (-1) (min 1 (adamX s ε (3 * k + 1) -
            ((1 / 2 : ℝ) / Real.sqrt ((3 * k + 1 : ℕ) : ℝ)) * adamCoeff s (3 * k + 1) /
              Real.sqrt (adamV s (3 * k + 1) + ε))) := by
        change adamX s ε ((3 * k) + 2) = _
        rfl
      rw [hdef, hk1, hc1]
      change max (-1) (min 1 (1 - d1)) = 1 - d1
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    have hx3 : adamX s ε (3 * k + 3) = min 1 (1 - d1 + d2) := by
      have hdef : adamX s ε (3 * k + 3) =
          max (-1) (min 1 (adamX s ε (3 * k + 2) -
            ((1 / 2 : ℝ) / Real.sqrt ((3 * k + 2 : ℕ) : ℝ)) * adamCoeff s (3 * k + 2) /
              Real.sqrt (adamV s (3 * k + 2) + ε))) := by
        change adamX s ε ((3 * k + 1) + 2) = _
        rfl
      rw [hdef, hx2, hc2]
      have harg : 1 - d1 - (1 / 2 : ℝ) / Real.sqrt n2 * (-s) / Real.sqrt (adamV s (3 * k + 2) + ε) =
          1 - d1 + d2 := by dsimp [d2]; ring
      change max (-1) (min 1 (1 - d1 - (1 / 2 : ℝ) / Real.sqrt n2 * (-s) /
        Real.sqrt (adamV s (3 * k + 2) + ε))) = min 1 (1 - d1 + d2)
      rw [harg, max_eq_right (le_min (by norm_num) (by linarith))]
    have hx4 : adamX s ε (3 * (k + 1) + 1) = 1 := by
      have hdef : adamX s ε (3 * (k + 1) + 1) =
          max (-1) (min 1 (adamX s ε (3 * k + 3) -
            ((1 / 2 : ℝ) / Real.sqrt ((3 * k + 3 : ℕ) : ℝ)) * adamCoeff s (3 * k + 3) /
              Real.sqrt (adamV s (3 * k + 3) + ε))) := by
        change adamX s ε ((3 * k + 2) + 2) = _
        rfl
      rw [hdef, hx3, hc3]
      have harg : min 1 (1 - d1 + d2) -
          (1 / 2 : ℝ) / Real.sqrt n3 * (-s) / Real.sqrt (adamV s (3 * k + 3) + ε) =
          min 1 (1 - d1 + d2) + d3 := by dsimp [d3]; ring
      change max (-1) (min 1 (min 1 (1 - d1 + d2) - (1 / 2 : ℝ) / Real.sqrt n3 * (-s) /
        Real.sqrt (adamV s (3 * k + 3) + ε))) = 1
      rw [harg]
      have hge1 : 1 ≤ min 1 (1 - d1 + d2) + d3 := by
        by_cases hle : 1 ≤ 1 - d1 + d2
        · rw [min_eq_left hle]; linarith
        · rw [min_eq_right (le_of_not_ge hle)]; linarith
      rw [min_eq_left hge1, max_eq_right (by norm_num)]
    refine ⟨?_, ?_, ?_, ?_, hx4⟩
    · linarith
    · linarith
    · rw [hx3]; exact le_min (by norm_num) (by linarith)
    · rw [hx3]; exact min_le_left _ _
  have h1 : ∀ k : ℕ, adamX s ε (3 * k + 1) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact (hstep_cycle k ih).2.2.2.2
  intro k
  have hst := hstep_cycle k (h1 k)
  exact ⟨h1 k, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1⟩

private lemma sum_Icc_triple (g : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 (3 * m), g t =
      ∑ k ∈ Finset.range m, (g (3 * k + 1) + g (3 * k + 2) + g (3 * k + 3)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hsplit : Finset.Icc 1 (3 * (m + 1)) =
        Finset.Icc 1 (3 * m) ∪ {3 * m + 1, 3 * m + 2, 3 * m + 3} := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (3 * m)) {3 * m + 1, 3 * m + 2, 3 * m + 3} := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [Finset.mem_Icc] at ht1
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h3 : ∑ t ∈ ({3 * m + 1, 3 * m + 2, 3 * m + 3} : Finset ℕ), g t =
        g (3 * m + 1) + g (3 * m + 2) + g (3 * m + 3) := by
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      ring
    rw [h3]

private lemma adam_nonconv_of_eps (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ (d : ℕ) (F : Set (Fin d → ℝ)) (D_inf G_inf : ℝ)
      (f : ℕ → (Fin d → ℝ) → ℝ) (grad_f : ℕ → (Fin d → ℝ) → Fin d → ℝ)
      (α β₁ β₂ : ℝ) (x g m v : ℕ → Fin d → ℝ),
      Audit.A9083.IsOnlineConvexProblem F D_inf G_inf f grad_f ∧
      0 < α ∧ 0 ≤ β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧
      β₁ < Real.sqrt β₂ ∧ β₁ ^ 2 / Real.sqrt β₂ < 1 ∧
      Audit.A9083.IsAdamRun F grad_f α β₁ β₂ ε x g m v ∧
      ¬ Filter.Tendsto (fun T : ℕ => Audit.A9083.regret f x F T / (T : ℝ)) Filter.atTop (nhds 0) := by
  let s : ℝ := max 1 (10 * Real.sqrt ε)
  have hs : 1 ≤ s := le_max_left _ _
  have hεs : ε ≤ s ^ 2 / 100 := by
    have h1 : 10 * Real.sqrt ε ≤ s := le_max_right _ _
    have h2 : (10 * Real.sqrt ε) ^ 2 ≤ s ^ 2 := by nlinarith [Real.sqrt_nonneg ε]
    rw [mul_pow, Real.sq_sqrt hε] at h2
    linarith
  let f : ℕ → (Fin 1 → ℝ) → ℝ := fun t y => adamCoeff s t * y 0
  let grad_f : ℕ → (Fin 1 → ℝ) → Fin 1 → ℝ := fun t _ _ => adamCoeff s t
  let x : ℕ → Fin 1 → ℝ := fun t _ => adamX s ε t
  let g : ℕ → Fin 1 → ℝ := fun t _ => adamCoeff s t
  let m : ℕ → Fin 1 → ℝ := fun t => if t = 0 then 0 else fun _ => adamCoeff s t
  let v : ℕ → Fin 1 → ℝ := fun t _ => adamV s t
  refine ⟨1, adamBox, 2, 3 * s, f, grad_f, 1 / 2, 0, 1 / 100, x, g, m, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsOnlineConvexProblem
    refine ⟨by norm_num, ⟨0, by simp [adamBox]⟩, ?_, ?_, ?_, by linarith, ?_, ?_, ?_⟩
    · -- IsClosed adamBox
      have hset : adamBox = (fun y : Fin 1 → ℝ => y 0) ⁻¹' Set.Icc (-1) 1 := by
        ext y; simp [adamBox, Set.mem_Icc]
      rw [hset]
      exact isClosed_Icc.preimage (continuous_apply 0)
    · -- Convex ℝ adamBox
      intro y1 hy1 y2 hy2 a b ha hb hab
      simp only [adamBox, Set.mem_setOf_eq] at hy1 hy2 ⊢
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      constructor <;> nlinarith
    · -- HasBoundedInfDiam
      refine ⟨by norm_num, ?_⟩
      intro y1 hy1 y2 hy2 i
      fin_cases i
      rcases hy1 with ⟨h1a, h1b⟩
      rcases hy2 with ⟨h2a, h2b⟩
      change |y1 0 - y2 0| ≤ 2
      rw [abs_le]
      constructor <;> linarith
    · -- ConvexOn
      intro t _
      refine ⟨?_, ?_⟩
      · intro y1 hy1 y2 hy2 a b ha hb hab
        simp only [adamBox, Set.mem_setOf_eq] at hy1 hy2 ⊢
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        constructor <;> nlinarith
      · intro y1 _ y2 _ a b _ _ _
        simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
    · -- HasGradAt
      intro t _ y _
      unfold Audit.A9083.HasGradAt Audit.A9083.gradCLM
      simp only [Fin.sum_univ_one]
      have hproj : HasFDerivAt (fun z : Fin 1 → ℝ => z 0)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
      simpa [f, grad_f] using hproj.const_mul (adamCoeff s t)
    · -- gradient bound
      intro t _ _ _ i
      fin_cases i
      simp only [grad_f, adamCoeff]
      split_ifs
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · have : (0 : ℝ) < Real.sqrt (1 / 100) := Real.sqrt_pos.mpr (by norm_num)
    exact this
  · simp
  · -- IsAdamRun
    refine ⟨by simp [x, adamBox, adamX], by simp [m], by funext i; simp [v, adamV], ?_⟩
    intro t
    refine ⟨rfl, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i; simp [m, g]
    · intro i; fin_cases i; simp only [v, g, adamV]; ring
    · intro i; fin_cases i; exact adamV_pos hs hε t
    · have hproj := isWeightedProj_clamp (fun _ => Real.sqrt (adamV s (t + 1) + ε))
        (Real.sqrt_pos.mpr (adamV_pos hs hε t))
        (fun i => x (t + 1) i -
          ((1 / 2 : ℝ) / Real.sqrt ((t + 1 : ℕ) : ℝ)) * m (t + 1) i /
            Real.sqrt (v (t + 1) i + ε))
      have hxeq : x (t + 2) = fun _ => max (-1) (min 1
          (x (t + 1) 0 - ((1 / 2 : ℝ) / Real.sqrt ((t + 1 : ℕ) : ℝ)) * m (t + 1) 0 /
            Real.sqrt (v (t + 1) 0 + ε))) := by
        funext i
        fin_cases i
        simp [x, m, v, adamX]
      have hweq : (fun i : Fin 1 => Real.sqrt (v (t + 1) i + ε)) =
          (fun _ : Fin 1 => Real.sqrt (adamV s (t + 1) + ε)) := by
        funext i; fin_cases i; rfl
      rw [hweq, hxeq]
      exact hproj
  · -- ¬ Tendsto (regret / T) atTop (nhds 0)
    intro htend
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 / 3) (by norm_num)
    let M : ℕ := N + 1
    have h3M : N ≤ 3 * M := by omega
    have hdist := hN (3 * M) h3M
    rw [Real.dist_eq, sub_zero] at hdist
    have hreg_ge : 2 * (M : ℝ) * s ≤ Audit.A9083.regret f x adamBox (3 * M) := by
      unfold Audit.A9083.regret
      have hsum_alg : (M : ℝ) * s ≤ ∑ t ∈ Finset.Icc 1 (3 * M), f t (x t) := by
        rw [sum_Icc_triple (fun t => f t (x t)) M]
        have hterm : ∀ k ∈ Finset.range M,
            s ≤ f (3 * k + 1) (x (3 * k + 1)) +
              f (3 * k + 2) (x (3 * k + 2)) +
              f (3 * k + 3) (x (3 * k + 3)) := by
          intro k _
          have hcyc := adamX_cycle hs hε hεs k
          have hc1 : adamCoeff s (3 * k + 1) = 3 * s := by unfold adamCoeff; rw [if_pos (by omega)]
          have hc2 : adamCoeff s (3 * k + 2) = -s := by unfold adamCoeff; rw [if_neg (by omega)]
          have hc3 : adamCoeff s (3 * k + 3) = -s := by unfold adamCoeff; rw [if_neg (by omega)]
          simp only [f, x, hc1, hc2, hc3, hcyc.1]
          nlinarith [hcyc.2.2.1, hcyc.2.2.2.2]
        calc (M : ℝ) * s = ∑ _k ∈ Finset.range M, s := by simp [nsmul_eq_mul]
          _ ≤ ∑ k ∈ Finset.range M,
                (f (3 * k + 1) (x (3 * k + 1)) +
                 f (3 * k + 2) (x (3 * k + 2)) +
                 f (3 * k + 3) (x (3 * k + 3))) := Finset.sum_le_sum hterm
      have hinf_le : sInf ((fun y => ∑ t ∈ Finset.Icc 1 (3 * M), f t y) '' adamBox) ≤ -(M : ℝ) * s := by
        have hbdd : BddBelow ((fun y => ∑ t ∈ Finset.Icc 1 (3 * M), f t y) '' adamBox) := by
          refine ⟨-(3 * M : ℝ) * (3 * s), ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          simp only [adamBox, Set.mem_setOf_eq] at hy
          have hterm : ∀ t ∈ Finset.Icc 1 (3 * M), -(3 * s) ≤ f t y := by
            intro t _
            simp only [f, adamCoeff]
            split_ifs <;> nlinarith [hy.1, hy.2]
          calc -(3 * M : ℝ) * (3 * s) = ∑ _t ∈ Finset.Icc 1 (3 * M), -(3 * s) := by
                simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                have hcard : (3 * M + 1 - 1 : ℕ) = 3 * M := by omega
                rw [hcard]; push_cast; ring
            _ ≤ ∑ t ∈ Finset.Icc 1 (3 * M), f t y := Finset.sum_le_sum hterm
        have hmem : (-(M : ℝ) * s) ∈ (fun y => ∑ t ∈ Finset.Icc 1 (3 * M), f t y) '' adamBox := by
          refine ⟨fun _ => -1, by simp [adamBox], ?_⟩
          dsimp only
          rw [sum_Icc_triple (fun t => f t (fun _ => -1)) M]
          have hterm : ∀ k ∈ Finset.range M,
              f (3 * k + 1) (fun _ => -1) + f (3 * k + 2) (fun _ => -1) +
                f (3 * k + 3) (fun _ => -1) = -s := by
            intro k _
            have hc1 : adamCoeff s (3 * k + 1) = 3 * s := by unfold adamCoeff; rw [if_pos (by omega)]
            have hc2 : adamCoeff s (3 * k + 2) = -s := by unfold adamCoeff; rw [if_neg (by omega)]
            have hc3 : adamCoeff s (3 * k + 3) = -s := by unfold adamCoeff; rw [if_neg (by omega)]
            simp only [f, hc1, hc2, hc3]
            ring
          rw [Finset.sum_congr rfl hterm]
          simp [nsmul_eq_mul]
        exact csInf_le hbdd hmem
      linarith
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have hratio : (2 / 3 : ℝ) ≤ Audit.A9083.regret f x adamBox (3 * M) / ((3 * M : ℕ) : ℝ) := by
      have hcast : ((3 * M : ℕ) : ℝ) = 3 * (M : ℝ) := by push_cast; ring
      rw [hcast, le_div_iff₀ (by positivity)]
      nlinarith
    have habs_ge : (2 / 3 : ℝ) ≤ |Audit.A9083.regret f x adamBox (3 * M) / ((3 * M : ℕ) : ℝ)| :=
      hratio.trans (le_abs_self _)
    linarith

theorem prove_claim_1 : Audit.A9083.claim_1 := by
  obtain ⟨d, F, D_inf, G_inf, f, grad_f, α, β₁, β₂, x, g, m, v,
    hprob, hα, hβ1_0, hβ1_1, hβ2_0, hβ2_1, hlt, _, hrun, hnot⟩ :=
    adam_nonconv_of_eps 0 (le_refl 0)
  exact ⟨d, F, D_inf, G_inf, f, grad_f, α, β₁, β₂, x, g, m, v,
    hprob, hα, hβ1_0, hβ1_1, hβ2_0, hβ2_1, hlt, hrun, hnot⟩

theorem prove_claim_11 : Audit.A9083.claim_11 := by
  intro ε hε
  exact adam_nonconv_of_eps ε (le_of_lt hε)

end Sub.S10650
