import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6974

def repCount : List ℕ → ℕ → ℕ
  | [], n => if n = 0 then 1 else 0
  | a :: as, n =>
      if a = 0 then 0
      else ∑ k ∈ Finset.range (n / a + 1), repCount as (n - a * k)

def repCountZ (A : List ℕ) (n : ℤ) : ℕ :=
  if 0 ≤ n then repCount A n.toNat else 0

noncomputable def pFrob (A : List ℕ) (p : ℕ) : ℤ :=
  sSup {n : ℤ | repCountZ A n ≤ p}

/-- 论文 General p case 一节中的 Proposition：对印刷列表中的每对 (p, h)，当 i, k ≥ 3 且 k ≥ i + h 时，
    g_p(F_i, F_{i+2}, F_{i+k}) = g_p(F_i, F_{i+2})。
    印刷列表在 (24,8) 之后以省略号结尾，续列没有给出规则，未形式化。 -/
def claim_1 : Prop :=
  ∀ p h : ℕ,
    (p, h) ∈ [(3, 4), (4, 4), (5, 5), (6, 5), (7, 5), (8, 5), (9, 6), (10, 6), (11, 6),
      (12, 6), (13, 6), (14, 6), (15, 7), (16, 7), (17, 7), (18, 7), (19, 7), (20, 7),
      (21, 7), (22, 7), (23, 7), (24, 8)] →
    ∀ i k : ℕ, 3 ≤ i → 3 ≤ k → i + h ≤ k →
      pFrob [Nat.fib i, Nat.fib (i + 2), Nat.fib (i + k)] p =
        pFrob [Nat.fib i, Nat.fib (i + 2)] p

private lemma repCount_append_le (A : List ℕ) (c : ℕ) (hc : 0 < c) :
    ∀ n : ℕ, repCount A n ≤ repCount (A ++ [c]) n := by
  induction A with
  | nil =>
    intro n
    simp only [List.nil_append, repCount, Nat.ne_of_gt hc, ↓reduceIte]
    have h0 : 0 ∈ Finset.range (n / c + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
    have hle := Finset.single_le_sum (f := fun k => repCount [] (n - c * k)) (fun _ _ => Nat.zero_le _) h0
    simp only [Nat.mul_zero, Nat.sub_zero] at hle
    simpa only [repCount] using hle
  | @cons a as ih =>
    intro n
    by_cases ha : a = 0
    · subst ha
      simp [repCount]
    · simp only [List.cons_append, repCount, if_neg ha]
      exact Finset.sum_le_sum fun k _ => ih (n - a * k)

private lemma repCount_five_eq (m : ℕ) : repCount [5] m = if m % 5 = 0 then 1 else 0 := by
  simp only [repCount, OfNat.ofNat_ne_zero, ↓reduceIte]
  split_ifs with hm
  · have hmem : m / 5 ∈ Finset.range (m / 5 + 1) := Finset.mem_range.mpr (Nat.lt_succ_self _)
    have hdm := Nat.div_add_mod m 5
    rw [Finset.sum_eq_single (m / 5)]
    · simp [show m - 5 * (m / 5) = 0 by omega]
    · intro k hk_mem hk
      have hk_le : k < m / 5 + 1 := Finset.mem_range.mp hk_mem
      simp [show m - 5 * k ≠ 0 by omega]
    · intro h; exact absurd hmem h
  · refine Finset.sum_eq_zero fun k hk_mem => ?_
    have hk_le : k < m / 5 + 1 := Finset.mem_range.mp hk_mem
    have hdm := Nat.div_add_mod m 5
    simp [show m - 5 * k ≠ 0 by omega]

private lemma repCount_five_mul (t : ℕ) : 1 ≤ repCount [5] (5 * t) := by
  rw [repCount_five_eq, if_pos (Nat.mul_mod_right 5 t)]

private lemma repCount_2_5_step_eq (m : ℕ) : repCount [2, 5] (m + 10) = repCount [2, 5] m + 1 := by
  have h1 : repCount [2, 5] (m + 10) =
      ∑ k ∈ Finset.range (5 + (m / 2 + 1)), repCount [5] (m + 10 - 2 * k) := by
    rw [repCount, if_neg (by norm_num), show (m + 10) / 2 + 1 = 5 + (m / 2 + 1) by omega]
  rw [h1, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (m / 2 + 1), repCount [5] (m + 10 - 2 * (5 + x))) =
      repCount [2, 5] m := by
    rw [repCount, if_neg (by norm_num)]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    omega
  have hhead : (∑ j ∈ Finset.range 5, repCount [5] (m + 10 - 2 * j)) = 1 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, repCount_five_eq]
    have h0 : (m + 10 - 2 * 0) % 5 = m % 5 := by omega
    have h1' : (m + 10 - 2 * 1) % 5 = (m % 5 + 3) % 5 := by omega
    have h2 : (m + 10 - 2 * 2) % 5 = (m % 5 + 1) % 5 := by omega
    have h3 : (m + 10 - 2 * 3) % 5 = (m % 5 + 4) % 5 := by omega
    have h4 : (m + 10 - 2 * 4) % 5 = (m % 5 + 2) % 5 := by omega
    rw [h0, h1', h2, h3, h4]
    rcases (by omega : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4) with hm | hm | hm | hm | hm <;>
      rw [hm] <;> decide
  rw [htail, hhead, add_comm]

private lemma repCount_2_5_step (m : ℕ) : repCount [2, 5] m + 1 ≤ repCount [2, 5] (m + 10) := by
  rw [repCount_2_5_step_eq]

private lemma repCount_2_5_eq (q r : ℕ) : repCount [2, 5] (10 * q + r) = q + repCount [2, 5] r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 10 * (q + 1) + r = (10 * q + r) + 10 by omega, repCount_2_5_step_eq, ih]
    omega

private lemma repCount_2_5_ge_mul_ten (q r : ℕ) : q ≤ repCount [2, 5] (10 * q + r) := by
  induction q with
  | zero => exact Nat.zero_le _
  | succ q ih =>
    have hstep := repCount_2_5_step (10 * q + r)
    rw [show 10 * (q + 1) + r = (10 * q + r) + 10 by omega]
    omega

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hmem : (23, 7) ∈ [(3, 4), (4, 4), (5, 5), (6, 5), (7, 5), (8, 5), (9, 6), (10, 6), (11, 6),
      (12, 6), (13, 6), (14, 6), (15, 7), (16, 7), (17, 7), (18, 7), (19, 7), (20, 7),
      (21, 7), (22, 7), (23, 7), (24, 8)] := by decide
  have heq := h 23 7 hmem 3 10 (by norm_num) (by norm_num) (by norm_num)
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hfib5 : Nat.fib 5 = 5 := by decide
  have hfib13 : Nat.fib 13 = 233 := by decide
  rw [hfib3, hfib5, hfib13] at heq
  have h233_eq : repCount [2, 5] 233 = 23 := by
    rw [show (233 : ℕ) = 10 * 23 + 3 by norm_num, repCount_2_5_eq]
    have h3 : repCount [2, 5] 3 = 0 := by decide
    omega
  have h233_in : repCountZ [2, 5] 233 ≤ 23 := by
    simp [repCountZ, h233_eq]
  have hbdd_pair : ∀ n : ℤ, 240 ≤ n → 23 < repCountZ [2, 5] n := by
    intro n hn
    have hn0 : 0 ≤ n := by omega
    simp only [repCountZ, if_pos hn0]
    have hm : 240 ≤ n.toNat := by omega
    have hq := repCount_2_5_ge_mul_ten 24 (n.toNat - 240)
    rw [show 10 * 24 + (n.toNat - 240) = n.toNat by omega] at hq
    omega
  have hsmall_pair : ∀ k : ℕ, 234 ≤ k → k < 240 → 23 < repCount [2, 5] k := by
    intro k hk1 hk2
    interval_cases k
    · rw [show (234 : ℕ) = 10 * 23 + 4 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 4 = 1 := by decide
      omega
    · rw [show (235 : ℕ) = 10 * 23 + 5 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 5 = 1 := by decide
      omega
    · rw [show (236 : ℕ) = 10 * 23 + 6 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 6 = 1 := by decide
      omega
    · rw [show (237 : ℕ) = 10 * 23 + 7 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 7 = 1 := by decide
      omega
    · rw [show (238 : ℕ) = 10 * 23 + 8 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 8 = 1 := by decide
      omega
    · rw [show (239 : ℕ) = 10 * 23 + 9 by norm_num, repCount_2_5_eq]
      have : repCount [2, 5] 9 = 1 := by decide
      omega
  have hupp_pair : 233 ≤ pFrob [2, 5] 23 := by
    refine le_csSup ⟨240, ?_⟩ h233_in
    intro n hn
    change repCountZ [2, 5] n ≤ 23 at hn
    by_contra hlt
    have hgt : 234 ≤ n := by omega
    by_cases h240 : 240 ≤ n
    · have := hbdd_pair n h240; omega
    · have hn0 : 0 ≤ n := by omega
      rw [repCountZ, if_pos hn0] at hn
      have := hsmall_pair n.toNat (by omega) (by omega)
      omega
  have h233_triple : 23 < repCount [2, 5, 233] 233 := by
    have h1 : repCount [2, 5, 233] 233 =
        repCount [5, 233] 233 + ∑ x ∈ Finset.range (233 / 2), repCount [5, 233] (233 - 2 * (x + 1)) := by
      rw [repCount, if_neg (by norm_num)]
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have h2 : repCount [2, 5] 233 =
        repCount [5] 233 + ∑ x ∈ Finset.range (233 / 2), repCount [5] (233 - 2 * (x + 1)) := by
      rw [repCount, if_neg (by norm_num)]
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have h5_233 : repCount [5] 233 = 0 := by rw [repCount_five_eq]; norm_num
    have h5233_pos : 1 ≤ repCount [5, 233] 233 := by
      rw [repCount, if_neg (by norm_num)]
      have h0 : 0 ∈ Finset.range (233 / 5 + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ _)
      have hsub := Finset.single_le_sum (f := fun k => repCount [233] (233 - 5 * k)) (fun _ _ => Nat.zero_le _) h0
      simp only [Nat.mul_zero, Nat.sub_zero] at hsub
      have h233_1 : 1 ≤ repCount [233] 233 := by
        rw [repCount, if_neg (by norm_num)]
        have hmem1 : 1 ∈ Finset.range (233 / 233 + 1) := Finset.mem_range.mpr (by norm_num)
        have hs := Finset.single_le_sum (f := fun k => repCount [] (233 - 233 * k)) (fun _ _ => Nat.zero_le _) hmem1
        simpa [repCount] using hs
      exact le_trans h233_1 hsub
    have htail_le : ∑ x ∈ Finset.range (233 / 2), repCount [5] (233 - 2 * (x + 1)) ≤
        ∑ x ∈ Finset.range (233 / 2), repCount [5, 233] (233 - 2 * (x + 1)) :=
      Finset.sum_le_sum fun x _ => repCount_append_le [5] 233 (by norm_num) _
    omega
  have hsmall_triple : ∀ k : ℕ, 233 ≤ k → k < 240 → 23 < repCount [2, 5, 233] k := by
    intro k hk1 hk2
    rcases eq_or_lt_of_le hk1 with rfl | hk_gt
    · exact h233_triple
    · exact lt_of_lt_of_le (hsmall_pair k hk_gt hk2) (repCount_append_le [2, 5] 233 (by norm_num) k)
  have hgt_triple : ∀ n : ℤ, 233 ≤ n → 23 < repCountZ [2, 5, 233] n := by
    intro n hn
    have hn0 : 0 ≤ n := by omega
    simp only [repCountZ, if_pos hn0]
    by_cases h240 : 240 ≤ n
    · have h1 := hbdd_pair n h240
      simp only [repCountZ, if_pos hn0] at h1
      have h2 : repCount [2, 5] n.toNat ≤ repCount ([2, 5] ++ [233]) n.toNat :=
        repCount_append_le [2, 5] 233 (by norm_num) n.toNat
      simpa using lt_of_lt_of_le h1 h2
    · exact hsmall_triple n.toNat (by omega) (by omega)
  have hlow_triple : pFrob [2, 5, 233] 23 ≤ 232 := by
    refine csSup_le ⟨0, by decide⟩ ?_
    intro n hn
    change repCountZ [2, 5, 233] n ≤ 23 at hn
    by_contra hgt
    have := hgt_triple n (by omega)
    omega
  rw [heq] at hlow_triple
  omega

end Audit.A6974
