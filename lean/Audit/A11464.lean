import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11464

open scoped InnerProductSpace BigOperators

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n k : ℕ} {X : Fin n → E} {z : E} {L T : Finset (Fin n)}

-- Sections 1 and 2 identify covariances with inner products of unit vectors.
def modelSpace (X : Fin n → E) (T : Finset (Fin n)) : Submodule ℝ E :=
  Submodule.span ℝ (X '' (T : Set (Fin n)))

theorem model_finite (X : Fin n → E) (T : Finset (Fin n)) :
    FiniteDimensional ℝ (modelSpace X T) :=
  FiniteDimensional.span_of_finite ℝ (T.finite_toSet.image X)

noncomputable def fitted (X : Fin n → E) (z : E) (T : Finset (Fin n)) : E := by
  letI := model_finite X T
  exact (modelSpace X T).starProjection z

theorem fitted_mem (X : Fin n → E) (z : E) (T : Finset (Fin n)) :
    fitted X z T ∈ modelSpace X T := by
  let := model_finite X T
  exact (modelSpace X T).starProjection_apply_mem z

theorem fitted_orth (z : E) {v : E} (hv : v ∈ modelSpace X T) :
    ⟪z - fitted X z T, v⟫_ℝ = 0 := by
  let := model_finite X T
  exact Submodule.starProjection_inner_eq_zero z v hv

theorem model_mono (X : Fin n → E) (h : L ⊆ T) : modelSpace X L ≤ modelSpace X T :=
  Submodule.span_mono (Set.image_mono h)

theorem coefficients {v : E} (hv : v ∈ modelSpace X T) :
    ∃ a : Fin n → ℝ, ∑ j ∈ T, a j • X j = v :=
  (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hv

-- [REPAIR] SAFE_GENERALIZATION: The least squares projection also exists for dependent columns. Its value agrees with the nonsingular regression objective.
noncomputable def rSq (X : Fin n → E) (z : E) (T : Finset (Fin n)) : ℝ :=
  ‖fitted X z T‖ ^ 2

theorem fitted_inner (X : Fin n → E) (z : E) (T : Finset (Fin n)) :
    ⟪z, fitted X z T⟫_ℝ = rSq X z T := by
  have h := fitted_orth z (fitted_mem X z T)
  rw [inner_sub_left, real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp h

theorem regression_objective (X : Fin n → E) (hz : ‖z‖ = 1) (T : Finset (Fin n)) :
    rSq X z T = 1 - ‖z - fitted X z T‖ ^ 2 := by
  rw [norm_sub_sq_real, hz, fitted_inner]
  unfold rSq
  ring

theorem test_fit (z : E) {v : E} (hv : v ∈ modelSpace X T) :
    2 * ⟪z, v⟫_ℝ - ‖v‖ ^ 2 ≤ rSq X z T := by
  have h := fitted_orth z hv
  rw [inner_sub_left] at h
  have hn := sq_nonneg ‖fitted X z T - v‖
  rw [norm_sub_sq_real] at hn
  unfold rSq
  linarith only [h, hn]

-- The optimum over all real coefficients is attained, including on the empty set.
theorem least_squares (X : Fin n → E) (hz : ‖z‖ = 1) (T : Finset (Fin n)) :
    IsGreatest {r : ℝ | ∃ a : Fin n → ℝ, r = 1 - ‖z - ∑ j ∈ T, a j • X j‖ ^ 2}
      (rSq X z T) := by
  constructor
  · obtain ⟨a, ha⟩ := coefficients (fitted_mem X z T)
    exact ⟨a, by rw [ha, regression_objective X hz]⟩
  · rintro r ⟨a, rfl⟩
    have hv : ∑ j ∈ T, a j • X j ∈ modelSpace X T :=
      (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mpr ⟨a, rfl⟩
    rw [norm_sub_sq_real, hz]
    linarith only [test_fit z hv]

theorem rSq_mono (X : Fin n → E) (z : E) : Monotone (rSq X z) := by
  intro L T h
  have H := test_fit z (model_mono X h (fitted_mem X z L))
  rw [fitted_inner] at H
  unfold rSq at H ⊢
  linarith only [H]

theorem rSq_empty (X : Fin n → E) (z : E) : rSq X z ∅ = 0 := by
  obtain ⟨a, ha⟩ := coefficients (fitted_mem X z ∅)
  simp only [Finset.sum_empty] at ha
  simp [rSq, ← ha]

noncomputable def gain (f : Finset (Fin n) → ℝ) (L : Finset (Fin n)) (j : Fin n) : ℝ :=
  f (insert j L) - f L

-- Perturb the old fitted vector in just the jth direction.
theorem gain_test (hx : ∀ j, ‖X j‖ = 1) (z : E) (L : Finset (Fin n)) (j : Fin n) (c : ℝ) :
    2 * c * ⟪z - fitted X z L, X j⟫_ℝ - c ^ 2 ≤ gain (rSq X z) L j := by
  have hu := model_mono X (Finset.subset_insert j L) (fitted_mem X z L)
  have hv : X j ∈ modelSpace X (insert j L) :=
    Submodule.subset_span ⟨j, Finset.mem_insert_self j L, rfl⟩
  have h := test_fit z ((modelSpace X (insert j L)).add_mem hu
    ((modelSpace X (insert j L)).smul_mem c hv))
  rw [inner_add_right, fitted_inner, norm_add_sq_real, real_inner_smul_right,
    real_inner_smul_right, norm_smul, hx, mul_one, Real.norm_eq_abs, sq_abs] at h
  rw [inner_sub_left]
  unfold gain
  unfold rSq at h ⊢
  linarith only [h]

theorem sum_test (hx : ∀ j, ‖X j‖ = 1) (z : E) (L T : Finset (Fin n))
    (a : Fin n → ℝ) (t : ℝ) :
    2 * t * ⟪z - fitted X z L, ∑ j ∈ T, a j • X j⟫_ℝ - t ^ 2 * ∑ j ∈ T, a j ^ 2
      ≤ ∑ j ∈ T, gain (rSq X z) L j := by
  rw [inner_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [real_inner_smul_right]
  linarith only [gain_test hx z L j (t * a j)]

theorem gram_quadratic (X : Fin n → E) (T : Finset (Fin n)) (a : Fin n → ℝ) :
    ‖∑ j ∈ T, a j • X j‖ ^ 2 =
      ∑ i ∈ T, ∑ j ∈ T, a i * a j * ⟪X i, X j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, real_inner_smul_right, mul_assoc]

-- Section 2. The quadratic form of the Gram submatrix on T is
-- ‖∑ j ∈ T, a j • X j‖². Take the infimum of all its Rayleigh quotients.
-- [REPAIR] SAFE_GENERALIZATION: For an order exceeding n use all n columns. For s ≤ n this is exactly order s.
def sparseQuotients (X : Fin n → E) (s : ℕ) : Set ℝ :=
  {q | ∃ (T : Finset (Fin n)) (a : Fin n → ℝ), T.card = min s n ∧
    0 < ∑ j ∈ T, a j ^ 2 ∧ q = ‖∑ j ∈ T, a j • X j‖ ^ 2 / ∑ j ∈ T, a j ^ 2}

noncomputable def sparseMin (X : Fin n → E) (s : ℕ) : ℝ :=
  sInf (sparseQuotients X s)

theorem quotient_nonneg {s : ℕ} {q : ℝ} (h : q ∈ sparseQuotients X s) : 0 ≤ q := by
  obtain ⟨T, a, _, ha, rfl⟩ := h
  exact div_nonneg (sq_nonneg _) ha.le

-- Pad a smaller support with zero coefficients.
theorem quotient_mem {s : ℕ} (X : Fin n → E) (h : T.card ≤ s) (a : Fin n → ℝ)
    (ha : 0 < ∑ j ∈ T, a j ^ 2) :
    ‖∑ j ∈ T, a j • X j‖ ^ 2 / (∑ j ∈ T, a j ^ 2) ∈ sparseQuotients X s := by
  have hc : T.card ≤ n := by simpa using Finset.card_le_univ T
  obtain ⟨B, hB, _, hcB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T)
    (le_min h hc) (by simp)
  let b := fun j => if j ∈ T then a j else 0
  have hq : ∑ j ∈ B, b j ^ 2 = ∑ j ∈ T, a j ^ 2 := by
    calc
      _ = ∑ j ∈ T, b j ^ 2 := (Finset.sum_subset hB (by intro j _ hj; simp [b, hj])).symm
      _ = _ := Finset.sum_congr rfl (by intro j hj; simp [b, hj])
  have hv : ∑ j ∈ B, b j • X j = ∑ j ∈ T, a j • X j := by
    calc
      _ = ∑ j ∈ T, b j • X j := (Finset.sum_subset hB (by intro j _ hj; simp [b, hj])).symm
      _ = _ := Finset.sum_congr rfl (by intro j hj; simp [b, hj])
  exact ⟨B, b, hcB, by rwa [hq], by rw [hq, hv]⟩

theorem sparse_range {s : ℕ} (hx : ∀ j, ‖X j‖ = 1) (hn : 0 < n) (hs : 0 < s) :
    0 ≤ sparseMin X s ∧ sparseMin X s ≤ 1 := by
  let j : Fin n := ⟨0, hn⟩
  have hm : 1 ∈ sparseQuotients X s := by
    have h := quotient_mem (T := {j}) (s := s) X (by rw [Finset.card_singleton]; omega)
      (fun _ => 1) (by simp)
    simpa [hx] using h
  exact ⟨le_csInf ⟨1, hm⟩ (fun _ h => quotient_nonneg h),
    csInf_le ⟨0, fun _ h => quotient_nonneg h⟩ hm⟩

theorem sparse_bound {s : ℕ} (X : Fin n → E) (h : T.card ≤ s) (a : Fin n → ℝ) :
    sparseMin X s * ∑ j ∈ T, a j ^ 2 ≤ ‖∑ j ∈ T, a j • X j‖ ^ 2 := by
  rcases (Finset.sum_nonneg (s := T) (f := fun j => a j ^ 2)
    (fun j _ => sq_nonneg _)).eq_or_lt with he | hp
  · rw [← he, mul_zero]
    exact sq_nonneg _
  · exact (le_div_iff₀ hp).mp (csInf_le ⟨0, fun _ hq => quotient_nonneg hq⟩
      (quotient_mem X h a hp))

variable {f : Finset (Fin n) → ℝ} {U : Finset (Fin n)}

-- Definition of the submodularity ratio. Only L is confined to U.
-- [REPAIR] IMPLICIT_GUARD: Omit zero joint gains from the fractions. Every singleton gain in such a group is zero by monotonicity.
def activeRatios (f : Finset (Fin n) → ℝ) (U : Finset (Fin n)) (k : ℕ) : Set ℝ :=
  {q | ∃ L T : Finset (Fin n), L ⊆ U ∧ T.card ≤ k ∧ Disjoint L T ∧
    0 < f (L ∪ T) - f L ∧ q = (∑ j ∈ T, gain f L j) / (f (L ∪ T) - f L)}

-- [REPAIR] SAFE_GENERALIZATION: Include 1 for the empty group. The two convention lemmas below show exactly when this matters.
def ratioValues (f : Finset (Fin n) → ℝ) (U : Finset (Fin n)) (k : ℕ) : Set ℝ :=
  {q | q = 1 ∨ q ∈ activeRatios f U k}

noncomputable def subRatio (f : Finset (Fin n) → ℝ) (U : Finset (Fin n)) (k : ℕ) : ℝ :=
  sInf (ratioValues f U k)

theorem gains_nonneg (hf : Monotone f) (L T : Finset (Fin n)) :
    0 ≤ ∑ j ∈ T, gain f L j :=
  Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hf (Finset.subset_insert j L))

theorem ratioValues_nonneg (hf : Monotone f) {q : ℝ} (h : q ∈ ratioValues f U k) :
    0 ≤ q := by
  rcases h with rfl | ⟨L, T, _, _, _, hp, rfl⟩
  · exact zero_le_one
  · exact div_nonneg (gains_nonneg hf L T) hp.le

theorem ratio_range (hf : Monotone f) (U : Finset (Fin n)) (k : ℕ) :
    0 ≤ subRatio f U k ∧ subRatio f U k ≤ 1 := by
  have hm : 1 ∈ ratioValues f U k := Or.inl rfl
  exact ⟨le_csInf ⟨1, hm⟩ (fun _ h => ratioValues_nonneg hf h),
    csInf_le ⟨0, fun _ h => ratioValues_nonneg hf h⟩ hm⟩

theorem ratio_no_gain (hf : Monotone f) (h : ¬ (activeRatios f U k).Nonempty) :
    subRatio f U k = 1 := by
  apply le_antisymm (ratio_range hf U k).2
  apply le_csInf (show (ratioValues f U k).Nonempty from ⟨1, Or.inl rfl⟩)
  rintro q (rfl | hq)
  · exact le_rfl
  · exact (h ⟨q, hq⟩).elim

theorem ratio_active (hf : Monotone f) (hk : 0 < k) (h : (activeRatios f U k).Nonempty) :
    subRatio f U k = sInf (activeRatios f U k) := by
  have hb : BddBelow (ratioValues f U k) := ⟨0, fun _ hq => ratioValues_nonneg hf hq⟩
  have ha : BddBelow (activeRatios f U k) :=
    ⟨0, fun _ hq => ratioValues_nonneg hf (U := U) (k := k) (Or.inr hq)⟩
  apply le_antisymm
  · exact le_csInf h (fun _ hq => csInf_le hb (Or.inr hq))
  apply le_csInf (show (ratioValues f U k).Nonempty from ⟨1, Or.inl rfl⟩)
  rintro q (rfl | hq)
  · obtain ⟨r, hr⟩ := h
    have hmin := csInf_le ha hr
    obtain ⟨L, T, hl, _, hd, _, he⟩ := hr
    rcases (gains_nonneg hf L T).eq_or_lt with h0 | hp
    · rw [he, ← h0, zero_div] at hmin
      exact hmin.trans zero_le_one
    have hn : ∀ j ∈ T, 0 ≤ gain f L j :=
      fun j _ => sub_nonneg.mpr (hf (Finset.subset_insert j L))
    obtain ⟨j, hj, hjp⟩ := (Finset.sum_pos_iff_of_nonneg hn).mp hp
    have hjl : j ∉ L := fun hL => Finset.disjoint_left.mp hd hL hj
    apply csInf_le ha
    refine ⟨L, {j}, hl, by rw [Finset.card_singleton]; omega,
      Finset.disjoint_singleton_right.mpr hjl, ?_, ?_⟩
    · rw [Finset.union_singleton]
      exact hjp
    · rw [Finset.sum_singleton, Finset.union_singleton]
      exact (div_self hjp.ne').symm
  · exact csInf_le ha hq

theorem ratio_gain (hf : Monotone f) (h : L ⊆ U) (ht : T.card ≤ k) (hd : Disjoint L T) :
    subRatio f U k * (f (L ∪ T) - f L) ≤ ∑ j ∈ T, gain f L j := by
  by_cases hp : 0 < f (L ∪ T) - f L
  · apply (le_div_iff₀ hp).mp
    exact csInf_le ⟨0, fun _ hq => ratioValues_nonneg hf hq⟩
      (show _ ∈ ratioValues f U k from Or.inr ⟨L, T, h, ht, hd, hp, rfl⟩)
  · exact (mul_nonpos_of_nonneg_of_nonpos (ratio_range hf U k).1 (not_lt.mp hp)).trans
      (gains_nonneg hf L T)

theorem fit_difference (X : Fin n → E) (z : E) (h : L ⊆ T) :
    let v := fitted X z T - fitted X z L
    ⟪z - fitted X z L, v⟫_ℝ = ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 = rSq X z T - rSq X z L := by
  dsimp only
  have hu := model_mono X h (fitted_mem X z L)
  have hv := (modelSpace X T).sub_mem (fitted_mem X z T) hu
  constructor
  · rw [show z - fitted X z L = (z - fitted X z T) + (fitted X z T - fitted X z L)
      from (sub_add_sub_cancel z _ _).symm, inner_add_left, fitted_orth z hv, zero_add,
      real_inner_self_eq_norm_sq]
  · have hc := fitted_orth z hu
    rw [inner_sub_left, fitted_inner] at hc
    rw [norm_sub_sq_real, ← sub_eq_zero.mp hc]
    unfold rSq
    ring

-- Lemma on the sparse lower bound. Use the difference of fitted vectors
-- on L ∪ T and L, avoiding normalization of any zero residual.
theorem ratio_spectral (hx : ∀ j, ‖X j‖ = 1) (z : E) (hn : 0 < n)
    (hk : 0 < k) (hU : U.card ≤ k) :
    sparseMin X (2 * k) ≤ subRatio (rSq X z) U k := by
  have hr := sparse_range (s := 2 * k) hx hn (by omega)
  apply le_csInf (show (ratioValues (rSq X z) U k).Nonempty from ⟨1, Or.inl rfl⟩)
  rintro q (rfl | ⟨L, T, hL, hT, hd, hp, rfl⟩)
  · exact hr.2
  apply (le_div_iff₀ hp).mpr
  have hc : (L ∪ T).card ≤ 2 * k := by
    have hl := Finset.card_le_card hL
    have hlT := Finset.card_union_le L T
    omega
  have hsub : L ⊆ L ∪ T := Finset.subset_union_left
  have hv := (modelSpace X (L ∪ T)).sub_mem (fitted_mem X z (L ∪ T))
    (model_mono X hsub (fitted_mem X z L))
  obtain ⟨a, ha⟩ := coefficients hv
  have hs := sum_test hx z L (L ∪ T) a (sparseMin X (2 * k))
  have hb := sparse_bound X hc a
  obtain ⟨hi, he⟩ := fit_difference X z hsub
  have hz : ∑ j ∈ L, gain (rSq X z) L j = 0 :=
    Finset.sum_eq_zero fun j hj => by simp [gain, Finset.insert_eq_of_mem hj]
  rw [ha, hi, he, Finset.sum_union (f := gain (rSq X z) L) hd, hz, zero_add] at hs
  rw [ha, he] at hb
  linarith only [hs, mul_le_mul_of_nonneg_left hb hr.1]

-- Definition of Forward Regression. All maximizing ties are allowed.
-- [REPAIR] IMPLICIT_GUARD: Each step selects an unused column, as required by the size-k output at L842 and the candidate set at L1030.
def forward (f : Finset (Fin n) → ℝ) (k : ℕ) (G : ℕ → Finset (Fin n)) : Prop :=
  G 0 = ∅ ∧ ∀ i < k, ∃ j, j ∉ G i ∧ G (i+1) = insert j (G i) ∧
    ∀ t ∉ G i, f (insert t (G i)) ≤ f (G (i+1))

variable {G : ℕ → Finset (Fin n)}

theorem forward_card (hg : forward f k G) : (G k).card = k := by
  induction k with
  | zero => rw [hg.1, Finset.card_empty]
  | succ k ih =>
    obtain ⟨j, hj, he, _⟩ := hg.2 k (by omega)
    rw [he, Finset.card_insert_of_notMem hj, ih ⟨hg.1, fun i hi => hg.2 i (by omega)⟩]

theorem forward_subset (hg : forward f k G) {i : ℕ} (hi : i ≤ k) : G i ⊆ G k := by
  induction k with
  | zero => simp [Nat.eq_zero_of_le_zero hi]
  | succ k ih =>
    rcases hi.eq_or_lt with he | hl
    · rw [he]
    obtain ⟨j, _, hj, _⟩ := hg.2 k (by omega)
    rw [hj]
    exact Finset.Subset.trans (ih ⟨hg.1, fun t ht => hg.2 t (by omega)⟩ (by omega))
      (Finset.subset_insert _ _)

theorem forward_exists (f : Finset (Fin n) → ℝ) (hk : k ≤ n) :
    ∃ G, forward f k G := by
  induction k with
  | zero => exact ⟨fun _ => ∅, rfl, by intro i hi; omega⟩
  | succ k ih =>
    obtain ⟨G, hg⟩ := ih (by omega)
    have hc : (G k).card < (Finset.univ : Finset (Fin n)).card := by
      simpa [forward_card hg] using hk
    obtain ⟨j, hj, hm⟩ := Finset.exists_max_image _ (fun j => f (insert j (G k)))
      (Finset.sdiff_nonempty_of_card_lt_card hc)
    let H := fun i => if i = k+1 then insert j (G k) else G i
    refine ⟨H, by simp [H, hg.1], ?_⟩
    intro i hi
    by_cases he : i = k
    · subst i
      have h0 : H k = G k := ite_eq_right (by omega)
      have h1 : H (k+1) = insert j (G k) := ite_eq_left rfl
      rw [h0, h1]
      exact ⟨j, (Finset.mem_sdiff.mp hj).2, rfl,
        fun t ht => hm t (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ht⟩)⟩
    · have h0 : H i = G i := ite_eq_right (by omega)
      have h1 : H (i+1) = G (i+1) := ite_eq_right (by omega)
      rw [h0, h1]
      exact hg.2 i (by omega)

-- OPT from the start of Section 3, over supports of size exactly k.
theorem choices_nonempty (h : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).powersetCard k).Nonempty :=
  Finset.powersetCard_nonempty.mpr (by simpa using h)

noncomputable def optimum (f : Finset (Fin n) → ℝ) (h : k ≤ n) : ℝ :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).sup' (choices_nonempty h) f

theorem optimum_attained (f : Finset (Fin n) → ℝ) (h : k ≤ n) :
    ∃ O : Finset (Fin n), O.card = k ∧ optimum f h = f O := by
  obtain ⟨O, hO, he⟩ := Finset.exists_mem_eq_sup' (choices_nonempty h) f
  exact ⟨O, (Finset.mem_powersetCard.mp hO).2, he⟩

theorem sum_gain_upper (hf : Monotone f) (hg : forward f k G) {i : ℕ} (hi : i < k)
    (ht : T.card ≤ k) :
    ∑ j ∈ T, gain f (G i) j ≤ (k : ℝ) * (f (G (i+1)) - f (G i)) := by
  obtain ⟨j, _, he, hm⟩ := hg.2 i hi
  have hstep : f (G i) ≤ f (G (i+1)) := hf (by rw [he]; exact Finset.subset_insert j _)
  calc
    _ ≤ ∑ _j ∈ T, (f (G (i+1)) - f (G i)) := by
      apply Finset.sum_le_sum
      intro t _
      unfold gain
      refine sub_le_sub ?_ le_rfl
      by_cases h : t ∈ G i
      · simpa only [Finset.insert_eq_of_mem h] using hstep
      · exact hm t h
    _ = (T.card : ℝ) * (f (G (i+1)) - f (G i)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sub_nonneg.mpr hstep)

theorem ratio_step (hf : Monotone f) (hg : forward f k G) (ht : T.card ≤ k)
    {i : ℕ} (hi : i < k) :
    subRatio f (G k) k * (f T - f (G i)) ≤ (k : ℝ) * (f (G (i+1)) - f (G i)) := by
  have hc : (T \ G i).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans ht
  have hd : Disjoint (G i) (T \ G i) := by
    exact Finset.disjoint_left.mpr fun _ hj h => (Finset.mem_sdiff.mp h).2 hj
  have h := ratio_gain hf (forward_subset hg hi.le) hc hd
  rw [Finset.union_sdiff_self_eq_union] at h
  have hle : f T ≤ f (G i ∪ T) := hf Finset.subset_union_right
  exact (mul_le_mul_of_nonneg_left (sub_le_sub hle le_rfl)
    (ratio_range hf (G k) k).1).trans (h.trans (sum_gain_upper hf hg hi hc))

theorem geometric_bound (F : ℕ → ℝ) {M g : ℝ} (hk : 0 < k) (hm : 0 ≤ M)
    (hg : g ≤ 1) (h0 : F 0 = 0)
    (hs : ∀ i < k, g * (M - F i) ≤ (k : ℝ) * (F (i+1) - F i)) :
    (1 - Real.exp (-g)) * M ≤ F k := by
  have hp : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : g ≤ (k : ℝ) := hg.trans (by exact_mod_cast hk)
  have hc : 0 ≤ 1 - g / (k : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hle hp.le)
  have bound : ∀ i ≤ k, M - F i ≤ (1 - g / (k : ℝ)) ^ i * M := by
    intro i hi
    induction i with
    | zero => simp [h0]
    | succ i ih =>
      have h : g * (M - F i) / (k : ℝ) ≤ F (i+1) - F i :=
        (div_le_iff₀ hp).mpr (by rw [mul_comm (F (i+1) - F i)]; exact hs i hi)
      calc
        _ ≤ (1 - g / (k : ℝ)) * (M - F i) := by
          rw [div_eq_mul_inv] at h ⊢
          linarith only [h]
        _ ≤ (1 - g / (k : ℝ)) * ((1 - g / (k : ℝ)) ^ i * M) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) hc
        _ = _ := by rw [pow_succ]; ring
  have hx := (bound k le_rfl).trans
    (mul_le_mul_of_nonneg_right (Real.one_sub_div_pow_le_exp_neg hle) hm)
  linarith only [hx]

-- Each iteration may be compared against every column of a fixed support.
-- Summing a lower bound independent of i cancels the factor k.
theorem uniform_gain (F : ℕ → ℝ) {D : ℝ} (hk : 0 < k) (hz : F 0 = 0)
    (h : ∀ i < k, D ≤ (k : ℝ) * (F (i+1) - F i)) : D ≤ F k := by
  have hs := Finset.sum_le_sum (s := Finset.range k) (fun i hi => h i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_range_sub F, hz, sub_zero] at hs
  exact le_of_mul_le_mul_left hs (by exact_mod_cast hk)

theorem sparse_step (hx : ∀ j, ‖X j‖ = 1) (hg : forward (rSq X z) k G)
    (ht : T.card ≤ k) (hw : 0 ≤ sparseMin X k) {i : ℕ} (hi : i < k) :
    sparseMin X k / 4 * rSq X z T - sparseMin X k / 2 * rSq X z (G k) ≤
      (k : ℝ) * (rSq X z (G (i+1)) - rSq X z (G i)) := by
  obtain ⟨a, ha⟩ := coefficients (fitted_mem X z T)
  have hs := (sum_test hx z (G i) T a (sparseMin X k / 2)).trans
    (sum_gain_upper (rSq_mono X z) hg hi ht)
  rw [ha, inner_sub_left, fitted_inner] at hs
  have hb := sparse_bound X ht a
  rw [ha] at hb
  have hc := sq_nonneg ‖fitted X z (G i) - fitted X z T‖
  rw [norm_sub_sq_real] at hc
  have hm := rSq_mono X z (forward_subset hg hi.le)
  unfold rSq at hm hs ⊢
  linarith only [hs, mul_le_mul_of_nonneg_left hb hw, mul_nonneg hw hc,
    mul_le_mul_of_nonneg_left hm hw]

-- A direct k-sparse guarantee. No halving, parity or fixed-eigenvalue limit is needed.
theorem sparse_linear (hx : ∀ j, ‖X j‖ = 1) (hg : forward (rSq X z) k G)
    (ht : T.card ≤ k) (hk : 0 < k) (hn : 0 < n) :
    sparseMin X k / 6 * rSq X z T ≤ rSq X z (G k) := by
  have hw := sparse_range hx hn hk
  have h := uniform_gain (fun i => rSq X z (G i)) hk
    (show rSq X z (G 0) = 0 by rw [hg.1, rSq_empty]) (fun _ hi => sparse_step hx hg ht hw.1 hi)
  have hn0 : 0 ≤ rSq X z (G k) := sq_nonneg _
  linarith only [h, mul_le_mul_of_nonneg_right hw.2 hn0]

-- [REPAIR] SAFE_GENERALIZATION: Extend the half-power factor by its right limit 0 at zero eigenvalue.
noncomputable def halfScale (w : ℝ) : ℝ :=
  if w = 0 then 0 else (1/2 : ℝ) ^ (1 / w)

theorem explicit_scale {w M : ℝ} (hw : 0 ≤ w) (hm : 0 ≤ M) :
    (1 - Real.exp (-w)) * (halfScale w / 6) * M ≤ w / 6 * M := by
  have h : halfScale w ≤ 1 := by
    unfold halfScale
    split
    · exact zero_le_one
    · exact Real.rpow_le_one (by norm_num) (by norm_num) (div_nonneg zero_le_one hw)
  have hn : 0 ≤ 1 - Real.exp (-w) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw))
  apply mul_le_mul_of_nonneg_right _ hm
  linarith only [mul_le_mul_of_nonneg_left h hn, Real.one_sub_le_exp_neg w]

-- Section 3.1, thm:frapprox, L854-865. All tie choices are covered.
-- [REPAIR] IMPLICIT_GUARD: L628 uses k ≥ 1. Selecting k distinct columns at L842 requires k ≤ n.
-- [REPAIR] SAFE_GENERALIZATION: Allow dependent columns by using the original least squares objective at L518-526.
-- [REPAIR] SAFE_GENERALIZATION: If 2k exceeds n, take the sparse minimum at order n.
-- [REPAIR] IMPLICIT_GUARD: In L642-643 take ratios only for positive joint gains.
-- [REPAIR] SAFE_GENERALIZATION: When no positive joint gains exist set the ratio to 1. Otherwise the minimum is unchanged.
-- [REPAIR] TYPO_FIX: L1064-1072 bounds the output again in the last row. Retain the first comparison of factors but do not compare the two spectral factors to one another.
-- [REPAIR] SAFE_GENERALIZATION: Use (1/2)^(1/w) / 6 for the last Θ factor. For every positive w both comparison constants are 1/6 and the threshold k₀ is 1, independently of all inputs.
-- [REPAIR] SAFE_GENERALIZATION: At w = 0 extend the half-power factor by zero.
-- [REPAIR] SAFE_GENERALIZATION: Any real inner product space suffices since each selected span is finite dimensional. Also prove existence of a greedy path and the residual identity for R².
-- [REPAIR] SAFE_GENERALIZATION: Also prove the comparison λ₂ₖ ≤ γ and the stronger direct bound R² ≥ λₖ·OPT/6, in addition to the stated approximation guarantees.
def claim_1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n k : ℕ) (X : Fin n → E) (z : E), (∀ j, ‖X j‖ = 1) → ‖z‖ = 1 →
    0 < k → ∀ h : k ≤ n,
    (∃ G, forward (rSq X z) k G) ∧
    ∀ G, forward (rSq X z) k G →
    let M := optimum (rSq X z) h
    let R := rSq X z (G k)
    let g := subRatio (rSq X z) (G k) k
    let b := sparseMin X (2 * k)
    let w := sparseMin X k
    R = 1 - ‖z - fitted X z (G k)‖ ^ 2 ∧
    b ≤ g ∧
    (1 - Real.exp (-g)) * M ≤ R ∧
    (1 - Real.exp (-b)) * M ≤ (1 - Real.exp (-g)) * M ∧
    w / 6 * M ≤ R ∧
    (1 - Real.exp (-w)) * (halfScale w / 6) * M ≤ R

theorem prove_claim_1 : claim_1 := by
  unfold claim_1
  intro E _ _ n k X z hx hz hk h
  refine ⟨forward_exists _ h, ?_⟩
  intro G hg
  dsimp only
  obtain ⟨O, ho, he⟩ := optimum_attained (rSq X z) h
  rw [he]
  have hn := hk.trans_le h
  have hm : 0 ≤ rSq X z O := sq_nonneg _
  have hb := ratio_spectral hx z hn hk (forward_card hg).le
  have hw := sparse_linear hx hg ho.le hk hn
  refine ⟨regression_objective X hz _, hb, ?_, ?_, hw,
    (explicit_scale (sparse_range hx hn hk).1 hm).trans hw⟩
  · exact geometric_bound (fun i => rSq X z (G i)) hk hm (ratio_range (rSq_mono X z) (G k) k).2
      (show rSq X z (G 0) = 0 by rw [hg.1, rSq_empty]) (fun _ hi => ratio_step (rSq_mono X z) hg ho.le hi)
  · exact mul_le_mul_of_nonneg_right
      (sub_le_sub le_rfl (Real.exp_le_exp.mpr (neg_le_neg hb))) hm

end Audit.A11464
