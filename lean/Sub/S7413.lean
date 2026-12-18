import Mathlib
import Audit.A3895

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7413

open Audit.A3895
open scoped BigOperators Matrix Matrix.Norms.L2Operator ENNReal Nat

lemma pow_apply_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    ∀ (k : ℕ) (i j : Fin d), 0 ≤ (M ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero]
    by_cases h : i = j
    · simp [Matrix.one_apply, h]
    · simp [Matrix.one_apply, h]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

lemma pow_support_of_nonneg {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℝ}
    (hC : ∀ i j, 0 ≤ C i j) (h : ∀ i j, A i j ≠ 0 → C i j ≠ 0) :
    ∀ (k : ℕ) (i j : Fin d), (A ^ k) i j ≠ 0 → (C ^ k) i j ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro i j hij
    rw [pow_zero] at hij ⊢
    by_cases h' : i = j
    · simp [Matrix.one_apply, h']
    · simp [Matrix.one_apply, h'] at hij
  | succ k ih =>
    intro i j hij
    rw [pow_succ, Matrix.mul_apply] at hij ⊢
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have h1 : (A ^ k) i l ≠ 0 := left_ne_zero_of_mul hl
    have h2 : A l j ≠ 0 := right_ne_zero_of_mul hl
    have hpos : 0 < (C ^ k) i l * C l j :=
      mul_pos (lt_of_le_of_ne (pow_apply_nonneg hC k i l) (Ne.symm (ih i l h1)))
        (lt_of_le_of_ne (hC l j) (Ne.symm (h l j h2)))
    exact ne_of_gt (Finset.sum_pos' (fun l _ => mul_nonneg (pow_apply_nonneg hC k i l) (hC l j))
      ⟨l, Finset.mem_univ _, hpos⟩)

lemma entry_smul_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (i j : Fin d) :
    ((n !⁻¹ : ℝ) • M ^ n) i j = (M ^ n) i j / (n ! : ℝ) := by
  rw [Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma trace_smul_pow {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (n : ℕ) :
    Matrix.trace ((n !⁻¹ : ℝ) • M ^ n) = Matrix.trace (M ^ n) / (n ! : ℝ) := by
  rw [Matrix.trace_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma exp_apply_eq_tsum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (NormedSpace.exp M) i j = ∑' k : ℕ, (M ^ k) i j / (k ! : ℝ) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have h1 : HasSum (fun n : ℕ => ((n !⁻¹ : ℝ) • M ^ n) i) ((NormedSpace.exp M) i) :=
    Pi.hasSum.mp h i
  have h2 : HasSum (fun n : ℕ => ((n !⁻¹ : ℝ) • M ^ n) i j) ((NormedSpace.exp M) i j) :=
    Pi.hasSum.mp h1 j
  have h3 : (fun n : ℕ => ((n !⁻¹ : ℝ) • M ^ n) i j) = fun n : ℕ => (M ^ n) i j / (n ! : ℝ) := by
    funext n
    exact entry_smul_pow M n i j
  rw [h3] at h2
  exact h2.tsum_eq.symm

lemma exp_trace_eq_tsum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.trace (NormedSpace.exp M) = ∑' k : ℕ, Matrix.trace (M ^ k) / (k ! : ℝ) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have hcont : Continuous (fun N : Matrix (Fin d) (Fin d) ℝ => Matrix.trace N) :=
    show Continuous (Matrix.traceLinearMap (Fin d) ℝ ℝ) from
      LinearMap.continuous_of_finiteDimensional _
  have htr : HasSum (fun n : ℕ => Matrix.trace (M ^ n) / (n ! : ℝ))
      (Matrix.trace (NormedSpace.exp M)) := by
    have hmap := h.map (Matrix.traceLinearMap (Fin d) ℝ ℝ).toAddMonoidHom hcont
    convert hmap using 1
    · funext n
      simp only [Function.comp_apply]
      exact (trace_smul_pow M n).symm
    · rfl
  exact htr.tsum_eq.symm

lemma one_add_le_exp_apply {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    (i : Fin d) {k : ℕ} (hk : 1 ≤ k) :
    1 + (M ^ k) i i / (k ! : ℝ) ≤ (NormedSpace.exp M) i i := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have h1 : HasSum (fun n : ℕ => ((n !⁻¹ : ℝ) • M ^ n) i) ((NormedSpace.exp M) i) :=
    Pi.hasSum.mp h i
  have h2 : HasSum (fun n : ℕ => (M ^ n) i i / (n ! : ℝ)) ((NormedSpace.exp M) i i) := by
    have h2' := Pi.hasSum.mp h1 i
    convert h2' using 1
    funext n
    exact (entry_smul_pow M n i i).symm
  have hterm : ∀ n : ℕ, 0 ≤ (M ^ n) i i / (n ! : ℝ) := fun n =>
    div_nonneg (pow_apply_nonneg hM n i i) (Nat.cast_nonneg _)
  rw [← h2.tsum_eq]
  have hle := Summable.sum_le_tsum ({0, k} : Finset ℕ) (fun n _ => hterm n) h2.summable
  have hk0 : k ≠ 0 := by omega
  have hpair : ∑ n ∈ ({0, k} : Finset ℕ), (M ^ n) i i / (n ! : ℝ)
      = 1 + (M ^ k) i i / (k ! : ℝ) := by
    rw [Finset.sum_pair (Ne.symm hk0)]
    simp
  rw [hpair] at hle
  exact hle

lemma exp_apply_eq_one_of_trace_eq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (h : Matrix.trace (NormedSpace.exp M) = d) :
    ∀ i, (NormedSpace.exp M) i i = 1 := by
  have hge : ∀ i, 1 ≤ (NormedSpace.exp M) i i := by
    intro i
    have h1 := one_add_le_exp_apply hM i (k := 1) le_rfl
    have h2 : (0 : ℝ) ≤ M i i := hM i i
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1
    linarith
  have hsum : ∑ i, ((NormedSpace.exp M) i i - 1) = 0 := by
    have h1 : ∑ i, ((NormedSpace.exp M) i i - 1) = Matrix.trace (NormedSpace.exp M) - (d : ℝ) := by
      rw [Matrix.trace, Finset.sum_sub_distrib]
      simp [Fintype.card_fin]
    rw [h1, h, sub_self]
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ ((NormedSpace.exp M) i i - 1) :=
    fun i _ => sub_nonneg.mpr (hge i)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum
  intro i
  have hi := hall i (Finset.mem_univ i)
  linarith

lemma dag_iff_trace_exp {d : ℕ} {M C : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, 0 ≤ M i j) (hC : ∀ i j, 0 ≤ C i j) (hMC : ∀ i j, M i j = 0 ↔ C i j = 0) :
    ntearsDAG C ↔ Matrix.trace (NormedSpace.exp M) = d := by
  constructor
  · intro hDAG
    have hsupp : ∀ (k : ℕ) (i j : Fin d), (M ^ k) i j ≠ 0 → (C ^ k) i j ≠ 0 :=
      pow_support_of_nonneg hC fun i j h => fun hc => h ((hMC i j).mpr hc)
    have hMk : ∀ (k : ℕ), 1 ≤ k → ∀ i, (M ^ k) i i = 0 := by
      intro k hk i
      by_contra hne
      exact hsupp k i i hne (hDAG k hk i)
    have hzero : ∀ (k : ℕ), 1 ≤ k → Matrix.trace (M ^ k) = 0 := by
      intro k hk
      rw [Matrix.trace]
      exact Finset.sum_eq_zero fun i _ => hMk k hk i
    rw [exp_trace_eq_tsum]
    rw [tsum_eq_single 0]
    · simp [Matrix.trace_one, Fintype.card_fin]
    · intro k hk
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      rw [hzero k hk1]
      simp
  · intro htr
    have hdiag := exp_apply_eq_one_of_trace_eq hM htr
    have hMk : ∀ (k : ℕ), 1 ≤ k → ∀ i, (M ^ k) i i = 0 := by
      intro k hk i
      have h := one_add_le_exp_apply hM i hk
      rw [hdiag i] at h
      have hkpos : (0 : ℝ) < (k ! : ℝ) := by positivity
      have hx : (M ^ k) i i ≤ 0 := by
        have h1 : (M ^ k) i i / (k ! : ℝ) ≤ 0 := by linarith
        have h2 : (M ^ k) i i ≤ 0 * (k ! : ℝ) := (div_le_iff₀ hkpos).mp h1
        simpa using h2
      exact le_antisymm hx (pow_apply_nonneg hM k i i)
    have hsupp : ∀ (k : ℕ) (i j : Fin d), (C ^ k) i j ≠ 0 → (M ^ k) i j ≠ 0 :=
      pow_support_of_nonneg hM fun i j hc => by
        intro hm
        exact hc ((hMC i j).mp hm)
    intro k hk i
    by_contra hne
    exact hsupp k i i hne (hMk k hk i)

theorem prove_claim_1 : Audit.A3895.claim_1 := by
  intro d W
  have hM : ∀ i j, 0 ≤ ntearsHad W i j := by
    intro i j
    simp only [ntearsHad]
    exact mul_self_nonneg _
  have hC : ∀ i j, 0 ≤ ntearsAdj W i j := by
    intro i j
    simp only [ntearsAdj]
    split
    · exact le_rfl
    · norm_num
  have hMC : ∀ i j, ntearsHad W i j = 0 ↔ ntearsAdj W i j = 0 := by
    intro i j
    simp [ntearsHad, ntearsAdj]
  exact dag_iff_trace_exp hM hC hMC

theorem prove_claim_3 : Audit.A3895.claim_3 := by
  intro d B hB
  have hnonneg : ∀ i j, 0 ≤ B i j := by
    intro i j
    rcases hB i j with h | h <;> simp [h]
  exact dag_iff_trace_exp hnonneg hnonneg fun i j => Iff.rfl

end Sub.S7413
