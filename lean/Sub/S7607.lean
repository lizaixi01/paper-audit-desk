import Mathlib
import Audit.A6897

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7607

open scoped BigOperators Topology
open Filter Audit.A6897

lemma pow_nonneg' {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) :
    ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero =>
      intro i j
      simp only [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ m ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

lemma pow_pos_of_reach {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {a b : Fin n} (hab : graphReach A a b) : ∃ m : ℕ, 0 < (A ^ m) b a := by
  induction hab with
  | refl => exact ⟨0, by simp⟩
  | tail hbc hr ih =>
      rename_i b c
      obtain ⟨m, hm⟩ := ih
      refine ⟨m + 1, ?_⟩
      rw [pow_succ', Matrix.mul_apply]
      have hle : A c b * (A ^ m) b a ≤ ∑ l, A c l * (A ^ m) l a :=
        Finset.single_le_sum (f := fun l => A c l * (A ^ m) l a)
          (fun l _ => mul_nonneg (hA c l) (pow_nonneg' hA m l a)) (Finset.mem_univ b)
      have hpos : 0 < A c b * (A ^ m) b a := mul_pos hr hm
      linarith

lemma pow_pos_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {r : Fin n} (hr : 0 < A r r) (q : ℕ) : 0 < (A ^ q) r r := by
  induction q with
  | zero => simpa using hr
  | succ q ih =>
      rw [pow_succ', Matrix.mul_apply]
      have hle : A r r * (A ^ q) r r ≤ ∑ l, A r l * (A ^ q) l r :=
        Finset.single_le_sum (f := fun l => A r l * (A ^ q) l r)
          (fun l _ => mul_nonneg (hA r l) (pow_nonneg' hA q l r)) (Finset.mem_univ r)
      exact lt_of_lt_of_le (mul_pos hr ih) hle
lemma exists_pos_pow_to_root {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (root : Fin n) (hroot : ∀ v, graphReach A root v) (hloop : 0 < A root root) :
    ∃ m, 0 < m ∧ ∀ i, 0 < (A ^ m) i root := by
  have h : ∀ i : Fin n, ∃ m : ℕ, 0 < (A ^ m) i root := fun i => pow_pos_of_reach hA (hroot i)
  choose m hm using h
  have hS : ∀ i, 0 < (A ^ Finset.univ.sup m) i root := by
    intro i
    have hmi : m i ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ i)
    have hL : Finset.univ.sup m = m i + (Finset.univ.sup m - m i) := (Nat.add_sub_of_le hmi).symm
    rw [hL, pow_add, Matrix.mul_apply]
    have hle : (A ^ m i) i root * (A ^ (Finset.univ.sup m - m i)) root root ≤
        ∑ l, (A ^ m i) i l * (A ^ (Finset.univ.sup m - m i)) l root :=
      Finset.single_le_sum (f := fun l => (A ^ m i) i l * (A ^ (Finset.univ.sup m - m i)) l root)
        (fun l _ => mul_nonneg (pow_nonneg' hA (m i) i l) (pow_nonneg' hA _ l root)) (Finset.mem_univ root)
    exact lt_of_lt_of_le (mul_pos (hm i) (pow_pos_self hA hloop _)) hle
  refine ⟨Finset.univ.sup m + 1, Nat.succ_pos _, fun i => ?_⟩
  rw [pow_succ, Matrix.mul_apply]
  calc 0 < (A ^ Finset.univ.sup m) i root * A root root := mul_pos (hS i) hloop
    _ ≤ ∑ l, (A ^ Finset.univ.sup m) i l * A l root :=
        Finset.single_le_sum (f := fun l => (A ^ Finset.univ.sup m) i l * A l root)
          (fun l _ => mul_nonneg (pow_nonneg' hA _ i l) (hA l root)) (Finset.mem_univ root)

lemma scrambling_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (root : Fin n) (hroot : ∀ v, graphReach A root v) (hloop : 0 < A root root) :
    ∃ m, ∀ i1 i2, 0 < ∑ j, min ((A ^ m) i1 j) ((A ^ m) i2 j) := by
  obtain ⟨m, hmpos, hm⟩ := exists_pos_pow_to_root A hA root hroot hloop
  refine ⟨m, fun i1 i2 => ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg (fun j _ => le_min (pow_nonneg' hA m i1 j) (pow_nonneg' hA m i2 j))]
  exact ⟨root, Finset.mem_univ _, lt_min (hm i1) (hm i2)⟩
noncomputable def rowSup {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i => M i j

noncomputable def rowInf {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i => M i j

lemma le_rowSup {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (i : Fin n) :
    M i j ≤ rowSup hn M j := Finset.le_sup' (fun i => M i j) (Finset.mem_univ i)

lemma rowInf_le {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (i : Fin n) :
    rowInf hn M j ≤ M i j := Finset.inf'_le (fun i => M i j) (Finset.mem_univ i)

lemma rowSup_le {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) {a : ℝ}
    (h : ∀ i, M i j ≤ a) : rowSup hn M j ≤ a :=
  Finset.sup'_le _ _ (fun i _ => h i)

lemma le_rowInf {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) {a : ℝ}
    (h : ∀ i, a ≤ M i j) : a ≤ rowInf hn M j :=
  Finset.le_inf' _ _ (fun i _ => h i)

lemma exists_rowSup_eq {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∃ i, rowSup hn M j = M i j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' _ (fun i => M i j)
  exact ⟨i, hi⟩

lemma exists_rowInf_eq {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∃ i, rowInf hn M j = M i j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' _ (fun i => M i j)
  exact ⟨i, hi⟩

noncomputable def tau {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i1 =>
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i2 => ∑ l, max 0 (A i1 l - A i2 l)

lemma sum_max_le_tau {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) (i1 i2 : Fin n) :
    (∑ l, max 0 (A i1 l - A i2 l)) ≤ tau hn A := by
  refine le_trans (Finset.le_sup' (fun i2 => ∑ l, max 0 (A i1 l - A i2 l)) (Finset.mem_univ i2)) (Finset.le_sup' (fun i1 => Finset.univ.sup' _ fun i2 => ∑ l, max 0 (A i1 l - A i2 l)) (Finset.mem_univ i1))

lemma tau_nonneg {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ tau hn A := by
  refine le_trans ?_ (sum_max_le_tau hn A ⟨0, hn⟩ ⟨0, hn⟩)
  exact Finset.sum_nonneg fun l _ => le_max_left _ _
lemma gap_mul {n : ℕ} (hn : 0 < n) {M N : Matrix (Fin n) (Fin n) ℝ}
    (hMs : ∀ i, ∑ j, M i j = 1) (j : Fin n) :
    rowSup hn (M * N) j - rowInf hn (M * N) j ≤
      tau hn M * (rowSup hn N j - rowInf hn N j) := by
  obtain ⟨i1, hi1⟩ := exists_rowSup_eq hn (M * N) j
  obtain ⟨i2, hi2⟩ := exists_rowInf_eq hn (M * N) j
  rw [hi1, hi2, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : (∑ l, M i1 l * N l j) - (∑ l, M i2 l * N l j) =
      ∑ l, (M i1 l - M i2 l) * N l j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [h1]
  have hzero : (∑ l, (M i1 l - M i2 l)) = 0 := by
    rw [Finset.sum_sub_distrib, hMs i1, hMs i2, sub_self]
  have h2 : (∑ l, (M i1 l - M i2 l) * N l j) =
      ∑ l, (M i1 l - M i2 l) * (N l j - rowInf hn N j) := by
    rw [eq_comm]
    calc ∑ l, (M i1 l - M i2 l) * (N l j - rowInf hn N j)
        = ∑ l, ((M i1 l - M i2 l) * N l j - (M i1 l - M i2 l) * rowInf hn N j) := by
          apply Finset.sum_congr rfl
          intro l _
          ring
      _ = (∑ l, (M i1 l - M i2 l) * N l j) - ∑ l, (M i1 l - M i2 l) * rowInf hn N j := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ l, (M i1 l - M i2 l) * N l j) - (∑ l, (M i1 l - M i2 l)) * rowInf hn N j := by
          rw [Finset.sum_mul]
      _ = (∑ l, (M i1 l - M i2 l) * N l j) - 0 * rowInf hn N j := by rw [hzero]
      _ = ∑ l, (M i1 l - M i2 l) * N l j := by rw [zero_mul, sub_zero]
  rw [h2]
  have hgap : 0 ≤ rowSup hn N j - rowInf hn N j := by
    have h1 := rowInf_le hn N j ⟨0, hn⟩
    have h2 := le_rowSup hn N j ⟨0, hn⟩
    linarith
  have hterm : ∀ l, (M i1 l - M i2 l) * (N l j - rowInf hn N j) ≤
      max 0 (M i1 l - M i2 l) * (rowSup hn N j - rowInf hn N j) := by
    intro l
    have hNge : 0 ≤ N l j - rowInf hn N j := by linarith [rowInf_le hn N j l]
    have hNle : N l j - rowInf hn N j ≤ rowSup hn N j - rowInf hn N j :=
      by linarith [le_rowSup hn N j l]
    by_cases hc : 0 ≤ M i1 l - M i2 l
    · rw [max_eq_right hc]
      exact mul_le_mul (le_refl _) hNle hNge hc
    · rw [max_eq_left (le_of_lt (not_le.mp hc))]
      have hneg : (M i1 l - M i2 l) * (N l j - rowInf hn N j) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hc)) hNge
      simpa using hneg
  calc ∑ l, (M i1 l - M i2 l) * (N l j - rowInf hn N j)
      ≤ ∑ l, max 0 (M i1 l - M i2 l) * (rowSup hn N j - rowInf hn N j) :=
        Finset.sum_le_sum fun l _ => hterm l
    _ = (∑ l, max 0 (M i1 l - M i2 l)) * (rowSup hn N j - rowInf hn N j) := by
        rw [Finset.sum_mul]
    _ ≤ tau hn M * (rowSup hn N j - rowInf hn N j) :=
        mul_le_mul_of_nonneg_right (sum_max_le_tau hn M i1 i2) hgap
lemma pow_stochastic {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hAs : ∀ i, ∑ j, A i j = 1) (m : ℕ) :
    (∀ i j, 0 ≤ (A ^ m) i j) ∧ ∀ i, ∑ j, (A ^ m) i j = 1 := by
  induction m with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro i j
        simp only [pow_zero, Matrix.one_apply]
        split_ifs <;> norm_num
      · intro i
        simp [pow_zero, Matrix.one_apply]
  | succ m ih =>
      obtain ⟨ihn, ihs⟩ := ih
      refine ⟨?_, ?_⟩
      · intro i j
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun l _ => mul_nonneg (ihn i l) (hA l j)
      · intro i
        rw [pow_succ]
        simp only [Matrix.mul_apply]
        have : ∀ l, (∑ j, (A ^ m) i l * A l j) = (A ^ m) i l := by
          intro l
          rw [← Finset.mul_sum, hAs l, mul_one]
        rw [Finset.sum_comm]
        simp only [this]
        exact ihs i

lemma max_sub_min_eq (a b : ℝ) : max 0 (a - b) = a - min a b := by
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right hle, max_eq_right (by linarith)]

lemma tau_lt_one {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i, ∑ j, M i j = 1) (hscr : ∀ i1 i2, 0 < ∑ l, min (M i1 l) (M i2 l)) :
    tau hn M < 1 := by
  obtain ⟨i1, -, hi1⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i1 => Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i2 => ∑ l, max 0 (M i1 l - M i2 l))
  obtain ⟨i2, -, hi2⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i2 => ∑ l, max 0 (M i1 l - M i2 l))
  rw [tau, hi1, hi2]
  calc ∑ l, max 0 (M i1 l - M i2 l)
      = ∑ l, (M i1 l - min (M i1 l) (M i2 l)) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [max_sub_min_eq]
    _ = (∑ l, M i1 l) - ∑ l, min (M i1 l) (M i2 l) := by rw [Finset.sum_sub_distrib]
    _ = 1 - ∑ l, min (M i1 l) (M i2 l) := by rw [hM i1]
    _ < 1 := by linarith [hscr i1 i2]
lemma rowSup_pow_succ_le {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAs : ∀ i, ∑ j, A i j = 1) (j : Fin n) (k : ℕ) :
    rowSup hn (A ^ (k + 1)) j ≤ rowSup hn (A ^ k) j := by
  obtain ⟨i1, hi1⟩ := exists_rowSup_eq hn (A ^ (k + 1)) j
  rw [hi1, pow_succ', Matrix.mul_apply]
  calc ∑ l, A i1 l * (A ^ k) l j
      ≤ ∑ l, A i1 l * rowSup hn (A ^ k) j :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (le_rowSup hn (A ^ k) j l) (hA i1 l)
    _ = (∑ l, A i1 l) * rowSup hn (A ^ k) j := by rw [Finset.sum_mul]
    _ = rowSup hn (A ^ k) j := by rw [hAs i1, one_mul]

lemma rowInf_pow_le_succ {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAs : ∀ i, ∑ j, A i j = 1) (j : Fin n) (k : ℕ) :
    rowInf hn (A ^ k) j ≤ rowInf hn (A ^ (k + 1)) j := by
  obtain ⟨i1, hi1⟩ := exists_rowInf_eq hn (A ^ (k + 1)) j
  rw [hi1, pow_succ', Matrix.mul_apply]
  calc rowInf hn (A ^ k) j = (∑ l, A i1 l) * rowInf hn (A ^ k) j := by rw [hAs i1, one_mul]
    _ = ∑ l, A i1 l * rowInf hn (A ^ k) j := by rw [Finset.sum_mul]
    _ ≤ ∑ l, A i1 l * (A ^ k) l j :=
        Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (rowInf_le hn (A ^ k) j l) (hA i1 l)

lemma gap_pow_mul {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAs : ∀ i, ∑ j, A i j = 1) (m : ℕ) (j : Fin n) :
    ∀ q : ℕ, rowSup hn (A ^ (q * m)) j - rowInf hn (A ^ (q * m)) j ≤
      (tau hn (A ^ m)) ^ q * (rowSup hn (A ^ 0) j - rowInf hn (A ^ 0) j) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
      have heq : (q + 1) * m = m + q * m := by ring
      have hstep : rowSup hn (A ^ ((q + 1) * m)) j - rowInf hn (A ^ ((q + 1) * m)) j ≤
          tau hn (A ^ m) * (rowSup hn (A ^ (q * m)) j - rowInf hn (A ^ (q * m)) j) := by
        rw [heq, pow_add]
        exact gap_mul hn (fun i => (pow_stochastic hA hAs m).2 i) j
      calc rowSup hn (A ^ ((q + 1) * m)) j - rowInf hn (A ^ ((q + 1) * m)) j
          ≤ tau hn (A ^ m) * (rowSup hn (A ^ (q * m)) j - rowInf hn (A ^ (q * m)) j) := hstep
        _ ≤ tau hn (A ^ m) * ((tau hn (A ^ m)) ^ q *
              (rowSup hn (A ^ 0) j - rowInf hn (A ^ 0) j)) :=
            mul_le_mul_of_nonneg_left ih (tau_nonneg hn (A ^ m))
        _ = (tau hn (A ^ m)) ^ (q + 1) * (rowSup hn (A ^ 0) j - rowInf hn (A ^ 0) j) := by ring
lemma tendsto_row_pow {n : ℕ} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAs : ∀ i, ∑ j, A i j = 1)
    (m : ℕ) (hmpos : 0 < m) (hm : ∀ i1 i2, 0 < ∑ l, min ((A ^ m) i1 l) ((A ^ m) i2 l)) (j : Fin n) :
    ∀ i, Tendsto (fun k => (A ^ k) i j) atTop (𝓝 (⨅ k, rowSup hn (A ^ k) j)) := by
  have hmst := pow_stochastic hA hAs m
  have htau : tau hn (A ^ m) < 1 := tau_lt_one hn hmst.2 hm
  have htau0 : 0 ≤ tau hn (A ^ m) := tau_nonneg hn _
  have hu_ant : Antitone (fun k => rowSup hn (A ^ k) j) :=
    antitone_nat_of_succ_le (rowSup_pow_succ_le hn hA hAs j)
  have hl_mono : Monotone (fun k => rowInf hn (A ^ k) j) :=
    monotone_nat_of_le_succ (rowInf_pow_le_succ hn hA hAs j)
  have hle : ∀ k, rowInf hn (A ^ k) j ≤ rowSup hn (A ^ k) j := fun k =>
    le_trans (rowInf_le hn _ j ⟨0, hn⟩) (le_rowSup hn _ j ⟨0, hn⟩)
  have hu_bdd : BddBelow (Set.range fun k => rowSup hn (A ^ k) j) :=
    ⟨rowInf hn (A ^ 0) j, by
      rintro _ ⟨k, rfl⟩
      exact le_trans (hl_mono (Nat.zero_le k)) (hle k)⟩
  have hl_bdd : BddAbove (Set.range fun k => rowInf hn (A ^ k) j) :=
    ⟨rowSup hn (A ^ 0) j, by
      rintro _ ⟨k, rfl⟩
      exact le_trans (hle k) (hu_ant (Nat.zero_le k))⟩
  have hu := tendsto_atTop_ciInf hu_ant hu_bdd
  have hl := tendsto_atTop_ciSup hl_mono hl_bdd
  have hgeom : Tendsto (fun q => (tau hn (A ^ m)) ^ q * (rowSup hn (A ^ 0) j - rowInf hn (A ^ 0) j))
      atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one htau0 htau).mul_const
      (rowSup hn (A ^ 0) j - rowInf hn (A ^ 0) j)
    simpa using h
  have hsub : Tendsto (fun q => rowSup hn (A ^ (q * m)) j - rowInf hn (A ^ (q * m)) j)
      atTop (𝓝 0) :=
    squeeze_zero (fun q => by linarith [hle (q * m)])
      (fun q => gap_pow_mul hn hA hAs m j q) hgeom
  have hgap_ant : Antitone (fun k => rowSup hn (A ^ k) j - rowInf hn (A ^ k) j) := by
    intro a b hab
    have h1 := hu_ant hab
    have h2 := hl_mono hab
    linarith
  have hgap_nonneg : ∀ k, 0 ≤ rowSup hn (A ^ k) j - rowInf hn (A ^ k) j := fun k => by
    linarith [hle k]
  have hgap : Tendsto (fun k => rowSup hn (A ^ k) j - rowInf hn (A ^ k) j) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsub) ε hε
    refine ⟨N * m, fun k hk => ?_⟩
    have h1 : rowSup hn (A ^ k) j - rowInf hn (A ^ k) j ≤
        rowSup hn (A ^ (N * m)) j - rowInf hn (A ^ (N * m)) j := hgap_ant hk
    have h2 : rowSup hn (A ^ (N * m)) j - rowInf hn (A ^ (N * m)) j < ε := by
      have h3 := hN N (le_refl N)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hgap_nonneg _)] at h3
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgap_nonneg k)]
    exact lt_of_le_of_lt h1 h2
  have hUL : (⨆ k, rowInf hn (A ^ k) j) = ⨅ k, rowSup hn (A ^ k) j := by
    have h1 : Tendsto (fun k => rowSup hn (A ^ k) j - rowInf hn (A ^ k) j) atTop
        (𝓝 ((⨅ k, rowSup hn (A ^ k) j) - ⨆ k, rowInf hn (A ^ k) j)) := hu.sub hl
    have h2 := tendsto_nhds_unique h1 hgap
    linarith
  have hl' : Tendsto (fun k => rowInf hn (A ^ k) j) atTop (𝓝 (⨅ k, rowSup hn (A ^ k) j)) := by
    rw [← hUL]
    exact hl
  intro i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl' hu
    (fun k => rowInf_le hn _ j i) (fun k => le_rowSup hn _ j i)

theorem prove_claim_6 : Audit.A6897.claim_6 := by
  intro n A hst hgs
  rcases n with _ | n
  · exact ⟨hst, fun j => Fin.elim0 j, fun i => Fin.elim0 i⟩
  obtain ⟨hA, hAs⟩ := hst
  have hn : 0 < n + 1 := Nat.succ_pos n
  obtain ⟨root, hloop, hroot⟩ := hgs
  obtain ⟨m, hmpos, hm⟩ := exists_pos_pow_to_root A hA root hroot hloop
  have hscr : ∀ i1 i2, 0 < ∑ l, min ((A ^ m) i1 l) ((A ^ m) i2 l) := by
    intro i1 i2
    rw [Finset.sum_pos_iff_of_nonneg (fun j _ => le_min (pow_nonneg' hA m i1 j) (pow_nonneg' hA m i2 j))]
    exact ⟨root, Finset.mem_univ _, lt_min (hm i1) (hm i2)⟩
  exact ⟨⟨hA, hAs⟩, fun j => ⨅ k, rowSup hn (A ^ k) j, fun i j => tendsto_row_pow hn hA hAs m hmpos hscr j i⟩

end Sub.S7607
