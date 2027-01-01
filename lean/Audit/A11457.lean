import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11457

open scoped InnerProductSpace BigOperators

abbrev Signal (𝕜 : Type) [RCLike 𝕜] (n : ℕ) := EuclideanSpace 𝕜 (Fin n)

variable {𝕜 : Type} [RCLike 𝕜] {m n s : ℕ} {β : ℝ}

-- II.A. A set containing every nonzero coordinate need not be unique.
def IsSparse (s : ℕ) (u : Signal 𝕜 n) : Prop :=
  ∃ J : Finset (Fin n), J.card ≤ s ∧ ∀ i, i ∉ J → u i = 0

def BestSparse (s : ℕ) (w z : Signal 𝕜 n) : Prop :=
  IsSparse s z ∧ ∀ u, IsSparse s u → ‖w - z‖ ≤ ‖w - u‖

noncomputable def cut (J : Finset (Fin n)) (w : Signal 𝕜 n) : Signal 𝕜 n :=
  WithLp.toLp 2 (fun i => if i ∈ J then w i else 0)

theorem cut_apply (J : Finset (Fin n)) (w : Signal 𝕜 n) (i : Fin n) :
    cut J w i = if i ∈ J then w i else 0 := rfl

-- (11). Equal magnitudes on the two sides allow every tie choice.
-- [REPAIR] SAFE_GENERALIZATION: When s exceeds n, keep all n coordinates. For s ≤ n the cardinality is exactly s.
def HardThreshold (s : ℕ) (w z : Signal 𝕜 n) : Prop :=
  ∃ J : Finset (Fin n), J.card = min s n ∧
    (∀ i ∈ J, ∀ j ∉ J, ‖w j‖ ≤ ‖w i‖) ∧ z = cut J w

noncomputable def oneNorm (v : Signal 𝕜 n) : ℝ := ∑ i, ‖v i‖

-- The one-sided squared inequalities in (6) at order p.
def RIP (A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m) (p : ℕ) (β : ℝ) : Prop :=
  ∀ u, IsSparse p u → (1 - β) * ‖u‖ ^ 2 ≤ ‖A u‖ ^ 2 ∧ ‖A u‖ ^ 2 ≤ ‖u‖ ^ 2

open scoped Topology

-- I.B and (4). The same rectangular matrix acts on the Euclidean normed spaces.
noncomputable def sampling (Φ : Matrix (Fin m) (Fin n) 𝕜) :
    Signal 𝕜 n →L[𝕜] Signal 𝕜 m :=
  Φ.toEuclideanLin.toContinuousLinearMap

theorem sampling_adjoint (Φ : Matrix (Fin m) (Fin n) 𝕜) :
    (sampling Φ).adjoint = sampling Φ.conjTranspose := by
  unfold sampling
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_toContinuousLinearMap]

-- (11). Each step has its own choice of largest coordinates.
def IHT (A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m) (s : ℕ) (x : Signal 𝕜 m)
    (z : ℕ → Signal 𝕜 n) : Prop :=
  z 0 = 0 ∧ ∀ k, HardThreshold s (z k + A.adjoint (x - A (z k))) (z (k + 1))

-- (13). The denominator is used for the main theorem only with positive sparsity.
noncomputable def errorLevel (s : ℕ) (y t : Signal 𝕜 n) (e : Signal 𝕜 m) : ℝ :=
  ‖y - t‖ + oneNorm (y - t) / Real.sqrt s + ‖e‖

-- [REPAIR] IMPLICIT_GUARD: In (14) and (17) the logarithm of the ratio needs R,E > 0. Use the count only for E > 0.
-- [REPAIR] SAFE_GENERALIZATION: Use the natural ceiling, clipping negative counts to zero. At R = 0 take zero steps directly by (31).
noncomputable def iterationCount (R E : ℝ) : ℕ :=
  if R = 0 then 0 else ⌈Real.logb 2 (R / E)⌉₊

-- Equivalent stopping tests (31) and (32), including the zero signal.
theorem iterationCount_le_iff {R E : ℝ} (hR : 0 ≤ R) (hE : 0 < E) (k : ℕ) :
    iterationCount R E ≤ k ↔ (1/2 : ℝ) ^ k * R ≤ E := by
  by_cases h : R = 0
  · simp [iterationCount, h, hE.le]
  have hratio : 0 < R / E := div_pos (lt_of_le_of_ne hR (Ne.symm h)) hE
  rw [iterationCount, ite_eq_right h, Nat.ceil_le,
    Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hratio, Real.rpow_natCast,
    div_le_iff₀ hE, one_div, inv_pow, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)]

theorem iterationCount_zero {R E : ℝ} (hR : 0 ≤ R) (hE : 0 < E) (h : R ≤ E) :
    iterationCount R E = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [iterationCount_le_iff hR hE]
  simpa using h

-- The noise-free limit from (12) or (16), as discussed on page 9.
theorem vanishing_error {f : ℕ → ℝ} {R : ℝ} (hf : ∀ k, 0 ≤ f k)
    (h : ∀ k, f k ≤ (1/2 : ℝ) ^ k * R) :
    Filter.Tendsto f Filter.atTop (𝓝 0) := by
  have hp : Filter.Tendsto (fun k : ℕ => (1/2 : ℝ) ^ k * R) Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
        (by norm_num : (1/2 : ℝ) < 1)).mul_const R
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp hf h

-- Maximize the sum of magnitudes at fixed cardinality. Swapping any
-- retained coordinate for an omitted one cannot increase this sum.
theorem threshold_exists (s : ℕ) (w : Signal 𝕜 n) : ∃ z, HardThreshold s w z := by
  let F := (Finset.univ : Finset (Fin n)).powersetCard (min s n)
  have hF : F.Nonempty := Finset.powersetCard_nonempty.mpr (by simp)
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image F (fun K => ∑ i ∈ K, ‖w i‖) hF
  have hcard := (Finset.mem_powersetCard.mp hJ).2
  refine ⟨cut J w, J, hcard, ?_, rfl⟩
  intro i hi j hj
  have hn : j ∉ J.erase i := fun h => hj (Finset.mem_of_mem_erase h)
  have hswap : insert j (J.erase i) ∈ F := by
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hi, hcard]
  have h : (∑ k ∈ insert j (J.erase i), ‖w k‖) ≤ ∑ k ∈ J, ‖w k‖ := hmax _ hswap
  rw [Finset.sum_insert hn, ← Finset.add_sum_erase J (fun k => ‖w k‖) hi] at h
  exact le_of_add_le_add_right h

-- Cancel common indices. The largest discarded term of I is no larger
-- than any term in J outside I, and there are at least as many of the latter.
theorem largest_sum {I J : Finset (Fin n)} (f : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hc : I.card ≤ J.card)
    (hl : ∀ i ∈ J, ∀ j ∉ J, f j ≤ f i) :
    (∑ j ∈ I, f j) ≤ ∑ i ∈ J, f i := by
  apply Finset.sum_sdiff_le_sum_sdiff.mp
  by_cases h : (I \ J).Nonempty
  · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ f h
    calc
      ∑ j ∈ I \ J, f j ≤ ∑ _j ∈ I \ J, f k := Finset.sum_le_sum hmax
      _ ≤ ∑ _i ∈ J \ I, f k := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_sdiff_le_card_sdiff_iff.mpr hc)) (hf k)
      _ ≤ ∑ i ∈ J \ I, f i := Finset.sum_le_sum fun i hi =>
        hl i (Finset.mem_sdiff.mp hi).1 k (Finset.mem_sdiff.mp hk).2
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => hf i

theorem cut_error_sq (w : Signal 𝕜 n) (J : Finset (Fin n)) :
    ‖w - cut J w‖ ^ 2 = ‖w‖ ^ 2 - ∑ i ∈ J, ‖w i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Finset.sum_sdiff_eq_sub (Finset.subset_univ J), Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ J <;> simp [PiLp.sub_apply, cut_apply, h]

theorem threshold_best {w z : Signal 𝕜 n} (h : HardThreshold s w z) :
    BestSparse s w z := by
  obtain ⟨J, hJ, hl, rfl⟩ := h
  refine ⟨⟨J, hJ.le.trans (min_le_left _ _), fun i hi => ?_⟩, ?_⟩
  · simp [cut_apply, hi]
  rintro u ⟨I, hI, hu⟩
  have hc : I.card ≤ J.card := by
    rw [hJ]
    exact le_min hI (by simpa using I.card_le_univ)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖w - cut J w‖ ^ 2 ≤ ‖w - cut I w‖ ^ 2 := by
      rw [cut_error_sq, cut_error_sq]
      exact sub_le_sub_left (largest_sum (fun i => ‖w i‖ ^ 2) (fun _ => sq_nonneg _) hc
        (fun i hi j hj => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hl i hi j hj))) _
    _ ≤ ‖w - u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ I
      · simp only [PiLp.sub_apply, cut_apply, ite_eq_left hi, sub_self, norm_zero, zero_pow two_ne_zero]
        exact sq_nonneg _
      · simp [PiLp.sub_apply, cut_apply, hi, hu i hi]

theorem best_exists (s : ℕ) (w : Signal 𝕜 n) : ∃ z, BestSparse s w z :=
  (threshold_exists s w).imp (fun _ h => threshold_best h)

-- A trajectory exists for arbitrary data. The estimates below allow every trajectory.
theorem iht_exists (A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m) (s : ℕ) (x : Signal 𝕜 m) :
    ∃ z, IHT A s x z := by
  let nextStep := fun u : Signal 𝕜 n => Classical.choose
    (threshold_exists s (u + A.adjoint (x - A u)))
  let z := Nat.rec (motive := fun _ => Signal 𝕜 n) 0 (fun _ u => nextStep u)
  refine ⟨z, rfl, fun k => ?_⟩
  exact Classical.choose_spec (threshold_exists s (z k + A.adjoint (x - A (z k))))

theorem iht_sparse {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m} {x : Signal 𝕜 m}
    {z : ℕ → Signal 𝕜 n} (hz : IHT A s x z) (k : ℕ) : IsSparse s (z k) := by
  cases k with
  | zero =>
    rw [hz.1]
    exact ⟨∅, by simp, fun _ _ => rfl⟩
  | succ k => exact (threshold_best (hz.2 k)).1

-- All linear combinations of two consecutive errors live on the same three supports.
lemma iht_support_pair {t z z' : Signal 𝕜 n} (ht : IsSparse s t)
    (hz : IsSparse s z) (hz' : IsSparse s z') (c f : 𝕜) :
    IsSparse (3 * s) (c • (t - z) + f • (t - z')) := by
  obtain ⟨I, hI, htI⟩ := ht
  obtain ⟨J, hJ, hzJ⟩ := hz
  obtain ⟨K, hK, hzK⟩ := hz'
  refine ⟨I ∪ J ∪ K, ?_, ?_⟩
  · have hIJ := Finset.card_union_le I J
    have hIJK := Finset.card_union_le (I ∪ J) K
    omega
  · intro i hi
    simp only [Finset.mem_union, not_or] at hi
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, htI i hi.1.1,
      hzJ i hi.1.2, hzK i hi.2, sub_self, smul_zero, add_zero]

lemma iht_scaled_polarization (r d : Signal 𝕜 n) (a b : ℝ) :
    ‖(a : 𝕜) • r + (b : 𝕜) • d‖ ^ 2 - ‖(a : 𝕜) • r - (b : 𝕜) • d‖ ^ 2 =
      4 * a * b * RCLike.re ⟪r, d⟫_𝕜 := by
  rw [norm_add_sq (𝕜 := 𝕜), norm_sub_sq (𝕜 := 𝕜), inner_smul_real_left,
    inner_smul_real_right, RCLike.smul_re, RCLike.smul_re]
  ring

-- Apply both sides of (6) to the sum and difference with equal-length summands.
lemma iht_polar_bound {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m}
    (hA : RIP A (3 * s) β) (hb : β < 1 / 8) {r d : Signal 𝕜 n}
    (hs : ∀ c f : 𝕜, IsSparse (3 * s) (c • r + f • d)) :
    RCLike.re ⟪r, d⟫_𝕜 - RCLike.re ⟪A r, A d⟫_𝕜 ≤ ‖r‖ * ‖d‖ / 8 := by
  by_cases hr : r = 0
  · simp [hr]
  by_cases hd : d = 0
  · simp [hd]
  let x := (‖d‖ : 𝕜) • r
  let y := (‖r‖ : 𝕜) • d
  have hsum : (7 / 8 : ℝ) * ‖x + y‖ ^ 2 ≤ ‖A (x + y)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_right (by linarith only [hb] : (7 / 8 : ℝ) ≤ 1 - β)
      (sq_nonneg _)).trans (hA _ (hs (‖d‖ : 𝕜) (‖r‖ : 𝕜))).1
  have hdif : ‖A (x - y)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    refine (hA (x - y) ?_).2
    simpa only [neg_smul, sub_eq_add_neg] using hs (‖d‖ : 𝕜) (-(‖r‖ : 𝕜))
  have hsize : ‖x + y‖ ^ 2 ≤ (2 * ‖d‖ * ‖r‖) ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_add_le x y).trans ?_
    simp only [x, y, norm_smul, RCLike.norm_ofReal, abs_norm]
    exact le_of_eq (by ring)
  have h1 : ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * ‖d‖ * ‖r‖ * RCLike.re ⟪r, d⟫_𝕜 :=
    iht_scaled_polarization r d _ _
  have h2 : ‖A (x + y)‖ ^ 2 - ‖A (x - y)‖ ^ 2 =
      4 * ‖d‖ * ‖r‖ * RCLike.re ⟪A r, A d⟫_𝕜 := by
    simp only [x, y, map_add, map_sub, map_smul]
    exact iht_scaled_polarization (A r) (A d) _ _
  have hpos : 0 < ‖d‖ * ‖r‖ := mul_pos (norm_pos_iff.mpr hd) (norm_pos_iff.mpr hr)
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hsum, hdif, hsize, h1, h2]

lemma iht_best_inner {t w z' : Signal 𝕜 n} (ho : ‖w - z'‖ ≤ ‖w - t‖) :
    ‖t - z'‖ ^ 2 ≤ 2 * RCLike.re ⟪t - w, t - z'⟫_𝕜 := by
  have h : ‖(t - w) - (t - z')‖ ≤ ‖t - w‖ := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev z' w, norm_sub_rev t w]
    exact ho
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [norm_sub_sq (𝕜 := 𝕜) (t - w) (t - z')] at hsq
  linarith only [hsq]

lemma iht_update_inner (A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m)
    (t z d : Signal 𝕜 n) (e : Signal 𝕜 m) :
    RCLike.re ⟪t - (z + A.adjoint (A t + e - A z)), d⟫_𝕜 =
      RCLike.re ⟪t - z, d⟫_𝕜 - RCLike.re ⟪A (t - z), A d⟫_𝕜 -
        RCLike.re ⟪e, A d⟫_𝕜 := by
  rw [sub_add_eq_sub_sub, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
    add_sub_right_comm, ← map_sub, inner_add_left, map_sub, map_add, sub_add_eq_sub_sub]

-- Use a non-strict recursion for (16), including equality at zero residual and zero noise.
theorem step_estimate {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m}
    (hA : RIP A (3 * s) β) (hb : β < 1 / 8) {t z z' : Signal 𝕜 n}
    (ht : IsSparse s t) (hz : IsSparse s z) (e : Signal 𝕜 m)
    (hp : BestSparse s (z + A.adjoint (A t + e - A z)) z') :
    ‖t - z'‖ ≤ (1 / 2 : ℝ) * ‖t - z‖ + 2 * ‖e‖ := by
  have hs := iht_support_pair ht hz hp.1
  have hpol := iht_polar_bound hA hb hs
  have hsp : IsSparse (3 * s) (t - z') := by simpa using hs 0 1
  have hd : ‖A (t - z')‖ ≤ ‖t - z'‖ := le_of_sq_le_sq (hA _ hsp).2 (norm_nonneg _)
  have he : -RCLike.re ⟪e, A (t - z')⟫_𝕜 ≤ ‖e‖ * ‖t - z'‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (norm_nonneg e))
    simpa only [inner_neg_left, map_neg, norm_neg] using
      re_inner_le_norm (𝕜 := 𝕜) (-e) (A (t - z'))
  have hq := iht_best_inner (hp.2 t ht)
  rw [iht_update_inner] at hq
  by_cases hzero : t - z' = 0
  · rw [hzero, norm_zero]
    exact add_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))
      (mul_nonneg (by norm_num) (norm_nonneg _))
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hzero)
  linarith only [hq, hpol, he, mul_nonneg (norm_nonneg (t - z)) (norm_nonneg (t - z'))]

-- Test the upper bound on the restriction of the adjoint vector itself.
theorem adjoint_cut_bound {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m}
    (hA : ∀ u, IsSparse s u → ‖A u‖ ≤ ‖u‖)
    (w : Signal 𝕜 m) (J : Finset (Fin n)) (hJ : J.card ≤ s) :
    ‖cut J (A.adjoint w)‖ ≤ ‖w‖ := by
  let c := cut J (A.adjoint w)
  have hc : IsSparse s c := by
    refine ⟨J, hJ, fun i hi => ?_⟩
    exact (cut_apply J (A.adjoint w) i).trans (ite_eq_right hi)
  have hinner : inner 𝕜 c c = inner 𝕜 c (A.adjoint w) := by
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ J <;> simp [c, cut_apply, hi]
  change ‖c‖ ≤ ‖w‖
  rcases eq_or_lt_of_le (norm_nonneg c) with he | hp
  · rw [← he]
    exact norm_nonneg _
  refine le_of_mul_le_mul_left ?_ hp
  calc
    ‖c‖ * ‖c‖ = RCLike.re (inner 𝕜 (A c) w) := by
      rw [← inner_self_eq_norm_mul_norm (𝕜 := 𝕜), hinner,
        ContinuousLinearMap.adjoint_inner_right]
    _ ≤ ‖A c‖ * ‖w‖ := re_inner_le_norm (𝕜 := 𝕜) (A c) w
    _ ≤ ‖c‖ * ‖w‖ := mul_le_mul_of_nonneg_right (hA _ hc) (norm_nonneg _)

-- A strict cutoff keeps fewer than s entries, even if several equal the cutoff.
theorem dual_large_card (b : Signal 𝕜 n) (r : ℝ) (hr : 0 ≤ r) (hs : 0 < s)
    (hcut : ∀ J : Finset (Fin n), J.card ≤ s → ‖cut J b‖ ≤ r) :
    (Finset.univ.filter fun i => r / Real.sqrt s < ‖b i‖).card < s := by
  refine lt_of_not_ge ?_
  intro h
  obtain ⟨J, hsub, hJ⟩ := Finset.exists_subset_card_eq h
  have hne : J.Nonempty := Finset.card_pos.mp (by rw [hJ]; exact hs)
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  apply not_lt_of_ge ((sq_le_sq₀ (norm_nonneg (cut J b)) hr).mpr (hcut J hJ.le))
  calc
    r ^ 2 = ∑ _i ∈ J, (r / Real.sqrt s) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hJ, div_pow, Real.sq_sqrt hs'.le,
        mul_div_cancel₀ _ hs'.ne']
    _ < ∑ i ∈ J, ‖cut J b i‖ ^ 2 := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro i hi
      rw [cut_apply, ite_eq_left hi]
      exact (sq_lt_sq₀ (div_nonneg hr (Real.sqrt_nonneg _)) (norm_nonneg _)).mpr
        (Finset.mem_filter.mp (hsub hi)).2
    _ ≤ ‖cut J b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun _ _ _ => sq_nonneg _)

theorem dual_split_bound (v b : Signal 𝕜 n) (J : Finset (Fin n)) (a : ℝ) (ha : 0 ≤ a)
    (hout : ∀ i, i ∉ J → ‖b i‖ ≤ a) :
    RCLike.re (inner 𝕜 v b) ≤ ‖v‖ * ‖cut J b‖ + oneNorm v * a := by
  refine le_trans ?_ (add_le_add_left (re_inner_le_norm (𝕜 := 𝕜) v (cut J b)) _)
  rw [PiLp.inner_apply, map_sum, PiLp.inner_apply, map_sum, oneNorm, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [cut_apply]
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi]
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) ha)
  · rw [ite_eq_right hi, inner_zero_right, map_zero, zero_add]
    exact (re_inner_le_norm (𝕜 := 𝕜) (v i) (b i)).trans
      (mul_le_mul_of_nonneg_left (hout i hi) (norm_nonneg _))

-- Lemma 3, (26), using only the upper bound on s-sparse vectors.
theorem upper_sparse_to_global {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m}
    (hA : ∀ u, IsSparse s u → ‖A u‖ ≤ ‖u‖) (hs : 0 < s) (v : Signal 𝕜 n) :
    ‖A v‖ ≤ ‖v‖ + oneNorm v / Real.sqrt s := by
  rcases eq_or_lt_of_le (norm_nonneg (A v)) with he | hp
  · rw [← he]
    unfold oneNorm
    exact add_nonneg (norm_nonneg _)
      (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.sqrt_nonneg _))
  let b := A.adjoint (A v)
  let a := ‖A v‖ / Real.sqrt s
  let J := Finset.univ.filter fun i => a < ‖b i‖
  have hcut : ∀ I : Finset (Fin n), I.card ≤ s → ‖cut I b‖ ≤ ‖A v‖ :=
    adjoint_cut_bound hA (A v)
  have hJ : J.card < s := dual_large_card b _ hp.le hs hcut
  have hout : ∀ i, i ∉ J → ‖b i‖ ≤ a := by
    intro i hi
    exact le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  refine le_of_mul_le_mul_right ?_ hp
  calc
    ‖A v‖ * ‖A v‖ = RCLike.re (inner 𝕜 v b) := by
      unfold b
      rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_mul_norm]
    _ ≤ ‖v‖ * ‖cut J b‖ + oneNorm v * a :=
      dual_split_bound v b J a (div_nonneg hp.le (Real.sqrt_nonneg _)) hout
    _ ≤ ‖v‖ * ‖A v‖ + oneNorm v * a :=
      add_le_add_left (mul_le_mul_of_nonneg_left (hcut J hJ.le) (norm_nonneg _)) _
    _ = (‖v‖ + oneNorm v / Real.sqrt s) * ‖A v‖ := by
      unfold a
      ring

theorem global_estimate {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m}
    (hA : RIP A (3 * s) β) (hs : 0 < s) (v : Signal 𝕜 n) :
    ‖A v‖ ≤ ‖v‖ + oneNorm v / Real.sqrt s := by
  refine upper_sparse_to_global (fun u hu => ?_) hs v
  obtain ⟨J, hJ, hzero⟩ := hu
  exact (sq_le_sq₀ (norm_nonneg (A u)) (norm_nonneg u)).mp
    (hA u ⟨J, by omega, hzero⟩).2

-- Iterate the one-step estimate from zero. This includes the initial iterate.
theorem sparse_error {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m}
    {t : Signal 𝕜 n} {x e : Signal 𝕜 m} {z : ℕ → Signal 𝕜 n}
    (hA : RIP A (3 * s) β) (hb : β < 1 / 8) (ht : IsSparse s t)
    (hx : x = A t + e) (hz : IHT A s x z) (k : ℕ) :
    ‖t - z k‖ ≤ (1/2 : ℝ) ^ k * ‖t‖ + 4 * ‖e‖ := by
  subst x
  induction k with
  | zero =>
    rw [hz.1, sub_zero, pow_zero, one_mul]
    exact le_add_of_nonneg_right (by positivity)
  | succ k ih =>
    have hstep := step_estimate hA hb ht (iht_sparse hz k) e (threshold_best (hz.2 k))
    rw [pow_succ]
    linarith only [ih, hstep]

-- When the geometric term is at most E, the estimate holds from that step onwards.
theorem stopping_estimates {f : ℕ → ℝ} {R E C : ℝ}
    (hR : 0 ≤ R) (hf : ∀ k, 0 ≤ f k)
    (hb : ∀ k, f k ≤ (1/2 : ℝ) ^ k * R + C * E) :
    (0 < E → ∀ k, iterationCount R E ≤ k → f k ≤ (C + 1) * E) ∧
    (E = 0 → Filter.Tendsto f Filter.atTop (𝓝 0)) := by
  constructor
  · intro hE k hk
    have h := (iterationCount_le_iff hR hE k).mp hk
    linarith only [hb k, h]
  · intro hE
    apply vanishing_error hf (R := R)
    simpa only [hE, mul_zero, add_zero] using hb

-- Corollary 1, (16) to (18), with the zero-noise limit.
theorem sparse_recovery {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m}
    {t : Signal 𝕜 n} {x e : Signal 𝕜 m} {z : ℕ → Signal 𝕜 n}
    (hA : RIP A (3 * s) β) (hb : β < 1 / 8) (ht : IsSparse s t)
    (hx : x = A t + e) (hz : IHT A s x z) :
    (∀ k, ‖t - z k‖ ≤ (1/2 : ℝ) ^ k * ‖t‖ + 4 * ‖e‖) ∧
    (0 < ‖e‖ → ∀ k, iterationCount ‖t‖ ‖e‖ ≤ k → ‖t - z k‖ ≤ 5 * ‖e‖) ∧
    (‖e‖ = 0 → Filter.Tendsto (fun k => ‖t - z k‖) Filter.atTop (𝓝 0)) := by
  have h := sparse_error hA hb ht hx hz
  have hstop := stopping_estimates (f := fun k => ‖t - z k‖) (E := ‖e‖)
    (C := 4) (norm_nonneg t) (fun _ => norm_nonneg _) h
  rw [show (4 : ℝ) + 1 = 5 by norm_num] at hstop
  exact ⟨h, hstop⟩

-- (27) to (30). Use the same iterates for the sparse signal with effective noise.
theorem signal_error {A : Signal 𝕜 n →L[𝕜] Signal 𝕜 m}
    {y t : Signal 𝕜 n} {x e : Signal 𝕜 m} {z : ℕ → Signal 𝕜 n}
    (hA : RIP A (3 * s) β) (hb : β < 1 / 8) (hs : 0 < s) (ht : IsSparse s t)
    (hx : x = A y + e) (hz : IHT A s x z) (k : ℕ) :
    ‖y - z k‖ ≤ (1/2 : ℝ) ^ k * ‖t‖ + 5 * errorLevel s y t e := by
  have hx' : x = A t + (A (y - t) + e) := by
    rw [hx, map_sub, ← add_assoc, add_comm (A t) (A y - A t), sub_add_cancel]
  have hnoise : ‖A (y - t) + e‖ ≤ errorLevel s y t e :=
    (norm_add_le _ _).trans (add_le_add_left (global_estimate hA hs (y - t)) _)
  have htail : ‖y - t‖ ≤ errorLevel s y t e := by
    apply le_trans _ (le_add_of_nonneg_right (norm_nonneg e))
    exact le_add_of_nonneg_right
      (div_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Real.sqrt_nonneg _))
  have htri : ‖y - z k‖ ≤ ‖y - t‖ + ‖t - z k‖ := by
    simpa only [dist_eq_norm] using dist_triangle y t (z k)
  have h := sparse_error hA hb ht hx' hz k
  linarith only [h, htri, hnoise, htail]

-- Theorem 1, page 5, (12) to (15). The vector t is any minimizing yˢ.
-- [REPAIR] SAFE_GENERALIZATION: Allow all finite dimensions, including zero. All positive dimensions are covered.
-- [REPAIR] IMPLICIT_GUARD: Take s > 0 since (13) divides by the square root of s.
-- [REPAIR] SAFE_GENERALIZATION: Allow any witness β to (6) at order 3s, covering the rescaled matrix when it satisfies (6).
-- [REPAIR] IMPLICIT_GUARD: Apply the logarithmic bound only for E > 0. The case ‖t‖ = 0 uses step zero directly.
-- [REPAIR] SAFE_GENERALIZATION: Negative step counts are clipped to zero. By (31) the estimate holds at the stated count and every later step.
-- [REPAIR] SAFE_GENERALIZATION: At E = 0 keep (12) and prove convergence of the error to zero, as discussed on page 9.
def claim_1 : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] (m n s : ℕ) (Φ : Matrix (Fin m) (Fin n) 𝕜) (β : ℝ)
    (y t : Signal 𝕜 n) (x e : Signal 𝕜 m) (z : ℕ → Signal 𝕜 n),
    0 < s → x = sampling Φ y + e → BestSparse s y t →
    RIP (sampling Φ) (3 * s) β → β < 1 / 8 → IHT (sampling Φ) s x z →
    let E := errorLevel s y t e
    (∀ k, ‖y - z k‖ ≤ (1/2 : ℝ) ^ k * ‖t‖ + 5 * E) ∧
    (0 < E → ∀ k, iterationCount ‖t‖ E ≤ k → ‖y - z k‖ ≤ 6 * E) ∧
    (E = 0 → Filter.Tendsto (fun k => ‖y - z k‖) Filter.atTop (𝓝 0))

theorem prove_claim_1 : claim_1 := by
  unfold claim_1
  intro 𝕜 _ m n s Φ β y t x e z hs hx ht hA hb hz
  have h := signal_error hA hb hs ht.1 hx hz
  have hstop := stopping_estimates (f := fun k => ‖y - z k‖) (E := errorLevel s y t e)
    (C := 5) (norm_nonneg t) (fun _ => norm_nonneg _) h
  rw [show (5 : ℝ) + 1 = 6 by norm_num] at hstop
  exact ⟨h, hstop⟩

end Audit.A11457
