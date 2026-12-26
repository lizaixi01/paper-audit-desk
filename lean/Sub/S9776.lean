import Mathlib
import Audit.A9031

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9776

open Audit.A9031

lemma repCount_nil (n : ℕ) : repCount ([] : List ℕ) n = if n = 0 then 1 else 0 := rfl

lemma repCount_single_five (m : ℕ) :
    repCount [5] m = if 5 ∣ m then 1 else 0 := by
  change (∑ k ∈ Finset.range (m / 5 + 1), repCount ([] : List ℕ) (m - 5 * k)) = _
  rw [Finset.sum_eq_single (m / 5)]
  · simp only [repCount_nil]
    have hsub : m - 5 * (m / 5) = m % 5 := by
      have h := Nat.div_add_mod m 5
      omega
    rw [hsub]
    have hiff : (m % 5 = 0) ↔ (5 ∣ m) :=
      ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩
    simp [hiff]
  · intro k hk hkne
    simp only [repCount_nil]
    have hklt : k < m / 5 := by
      have : k ≤ m / 5 := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      omega
    have hlt : 5 * k < m := by
      have h1 : 5 * (k + 1) ≤ 5 * (m / 5) := Nat.mul_le_mul_left 5 (by omega)
      have h2 : 5 * (m / 5) ≤ m := Nat.mul_div_le m 5
      omega
    have hne : m - 5 * k ≠ 0 := by omega
    simp [hne]
  · intro hnot
    simp at hnot

lemma repCount25_eq (n : ℕ) :
    repCount [2, 5] n =
      ∑ k ∈ Finset.range (n / 2 + 1), (if 5 ∣ (n - 2 * k) then 1 else 0) := by
  change (∑ k ∈ Finset.range (n / 2 + 1), repCount [5] (n - 2 * k)) = _
  apply Finset.sum_congr rfl
  intro k hk
  exact repCount_single_five (n - 2 * k)

lemma repCount25_period (n : ℕ) :
    repCount [2, 5] (n + 10) = repCount [2, 5] n + 1 := by
  rw [repCount25_eq, repCount25_eq]
  have hdiv : (n + 10) / 2 = n / 2 + 5 := by omega
  rw [hdiv]
  have hlen : n / 2 + 5 + 1 = (n / 2 + 1) + 5 := by omega
  rw [hlen, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ n / 2 := by
      have : k < n / 2 + 1 := Finset.mem_range.mp hk
      omega
    have hle : 2 * k ≤ n := by omega
    have hsub : n + 10 - 2 * k = (n - 2 * k) + 10 := by omega
    rw [hsub]
    have hiff : 5 ∣ (n - 2 * k) + 10 ↔ 5 ∣ (n - 2 * k) := by
      constructor
      · intro hd
        rw [add_comm] at hd
        have h10 : 5 ∣ (10 : ℕ) := by norm_num
        exact (Nat.dvd_add_iff_right h10).mpr hd
      · intro hd
        exact dvd_add hd (by norm_num)
    simp [hiff]
  · have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hr with hr | hr
    · have hterm : ∀ j < 5, n + 10 - 2 * (n / 2 + 1 + j) = 8 - 2 * j := by
        intro j hj
        have hdec : n = 2 * (n / 2) := by omega
        omega
      calc
        (∑ x ∈ Finset.range 5, (if 5 ∣ (n + 10 - 2 * (n / 2 + 1 + x)) then 1 else 0))
            = ∑ x ∈ Finset.range 5, (if 5 ∣ (8 - 2 * x) then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [hterm x (Finset.mem_range.mp hx)]
        _ = 1 := by decide
    · have hterm : ∀ j < 5, n + 10 - 2 * (n / 2 + 1 + j) = 9 - 2 * j := by
        intro j hj
        have hdec : n = 2 * (n / 2) + 1 := by omega
        omega
      calc
        (∑ x ∈ Finset.range 5, (if 5 ∣ (n + 10 - 2 * (n / 2 + 1 + x)) then 1 else 0))
            = ∑ x ∈ Finset.range 5, (if 5 ∣ (9 - 2 * x) then 1 else 0) := by
                apply Finset.sum_congr rfl
                intro x hx
                rw [hterm x (Finset.mem_range.mp hx)]
        _ = 1 := by decide

lemma repCount25_closed (n : ℕ) :
    repCount [2, 5] n = n / 10 + repCount [2, 5] (n % 10) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 10 ≤ n
    · have hper := repCount25_period (n - 10)
      have harg : n - 10 + 10 = n := by omega
      rw [harg] at hper
      have hrec := ih (n - 10) (by omega)
      rw [hper, hrec]
      have hmod : n % 10 = (n - 10) % 10 := by omega
      rw [hmod]
      have hdiv : n / 10 = (n - 10) / 10 + 1 := by omega
      omega
    · have hdiv : n / 10 = 0 := by omega
      have hmod : n % 10 = n := Nat.mod_eq_of_lt (by omega)
      rw [hdiv, hmod]
      omega

lemma repCount25_mod (r : ℕ) (hr : r < 10) :
    repCount [2, 5] r = if r = 1 ∨ r = 3 then 0 else 1 := by
  interval_cases r <;> decide

lemma repCount25_ge24 (n : ℕ) (hn : 234 ≤ n) : 24 ≤ repCount [2, 5] n := by
  rw [repCount25_closed n]
  have hmodlt : n % 10 < 10 := Nat.mod_lt _ (by decide)
  have hsmall := repCount25_mod (n % 10) hmodlt
  rw [hsmall]
  by_cases hbad : n % 10 = 1 ∨ n % 10 = 3
  · have hn240 : 240 ≤ n := by omega
    simp [hbad]
    omega
  · simp [hbad]
    omega

lemma repCount_nil_le_single233 (x : ℕ) : repCount ([] : List ℕ) x ≤ repCount [233] x := by
  rw [repCount_nil]
  change (if x = 0 then 1 else 0) ≤
    (∑ k ∈ Finset.range (x / 233 + 1), repCount ([] : List ℕ) (x - 233 * k))
  have hmem : 0 ∈ Finset.range (x / 233 + 1) := by simp
  have hs := Finset.single_le_sum
    (fun k hk => Nat.zero_le (repCount ([] : List ℕ) (x - 233 * k))) hmem
  simpa [repCount_nil] using hs

lemma repCount5_le_5233 (m : ℕ) : repCount [5] m ≤ repCount [5, 233] m := by
  change (∑ j ∈ Finset.range (m / 5 + 1), repCount ([] : List ℕ) (m - 5 * j)) ≤
    (∑ j ∈ Finset.range (m / 5 + 1), repCount [233] (m - 5 * j))
  apply Finset.sum_le_sum
  intro j hj
  exact repCount_nil_le_single233 (m - 5 * j)

lemma repCount25_le_25233 (n : ℕ) : repCount [2, 5] n ≤ repCount [2, 5, 233] n := by
  change (∑ k ∈ Finset.range (n / 2 + 1), repCount [5] (n - 2 * k)) ≤
    (∑ k ∈ Finset.range (n / 2 + 1), repCount [5, 233] (n - 2 * k))
  apply Finset.sum_le_sum
  intro k hk
  exact repCount5_le_5233 (n - 2 * k)

lemma repCount_single233_lt {x : ℕ} (hx : x < 233) : repCount [233] x = repCount ([] : List ℕ) x := by
  change (∑ k ∈ Finset.range (x / 233 + 1), repCount ([] : List ℕ) (x - 233 * k)) = _
  have hdiv : x / 233 = 0 := Nat.div_eq_of_lt hx
  rw [hdiv]
  simp

lemma repCount5_5233_lt {m : ℕ} (hm : m < 233) : repCount [5, 233] m = repCount [5] m := by
  change (∑ j ∈ Finset.range (m / 5 + 1), repCount [233] (m - 5 * j)) =
    (∑ j ∈ Finset.range (m / 5 + 1), repCount ([] : List ℕ) (m - 5 * j))
  apply Finset.sum_congr rfl
  intro j hj
  have hle : m - 5 * j ≤ m := Nat.sub_le _ _
  exact repCount_single233_lt (lt_of_le_of_lt hle hm)

lemma repCount25_25233_lt {n : ℕ} (hn : n < 233) : repCount [2, 5, 233] n = repCount [2, 5] n := by
  change (∑ k ∈ Finset.range (n / 2 + 1), repCount [5, 233] (n - 2 * k)) =
    (∑ k ∈ Finset.range (n / 2 + 1), repCount [5] (n - 2 * k))
  apply Finset.sum_congr rfl
  intro k hk
  have hle : n - 2 * k ≤ n := Nat.sub_le _ _
  exact repCount5_5233_lt (lt_of_le_of_lt hle hn)

lemma repCount233_233 : repCount [233] 233 = repCount ([] : List ℕ) 233 + 1 := by
  change (∑ l ∈ Finset.range (233 / 233 + 1), repCount ([] : List ℕ) (233 - 233 * l)) = _
  have hd : 233 / 233 = 1 := by norm_num
  rw [hd]
  rw [Finset.sum_range_succ']
  norm_num [repCount_nil]

lemma repCount5_5233_233 : repCount [5, 233] 233 = repCount [5] 233 + 1 := by
  change (∑ j ∈ Finset.range (233 / 5 + 1), repCount [233] (233 - 5 * j)) =
    (∑ j ∈ Finset.range (233 / 5 + 1), repCount ([] : List ℕ) (233 - 5 * j)) + 1
  have hdiv : 233 / 5 = 46 := by norm_num
  rw [hdiv]
  let F := fun j : ℕ => repCount [233] (233 - 5 * j)
  let G := fun j : ℕ => repCount ([] : List ℕ) (233 - 5 * j)
  have h0 : F 0 = G 0 + 1 := by
    dsimp [F, G]
    simpa using repCount233_233
  have hrest : ∀ j ∈ Finset.range 46, F (j + 1) = G (j + 1) := by
    intro j hj
    dsimp [F, G]
    have hlt : 233 - 5 * (j + 1) < 233 := by
      have : j < 46 := Finset.mem_range.mp hj
      omega
    exact repCount_single233_lt hlt
  calc
    (∑ j ∈ Finset.range (46 + 1), F j) = (∑ j ∈ Finset.range 46, F (j + 1)) + F 0 := by
      rw [Finset.sum_range_succ']
    _ = (∑ j ∈ Finset.range 46, G (j + 1)) + (G 0 + 1) := by
      rw [Finset.sum_congr rfl hrest, h0]
    _ = ((∑ j ∈ Finset.range 46, G (j + 1)) + G 0) + 1 := by omega
    _ = (∑ j ∈ Finset.range (46 + 1), G j) + 1 := by
      rw [Finset.sum_range_succ' (f := G) (n := 46)]

lemma repCount25_25233_233 : repCount [2, 5, 233] 233 = repCount [2, 5] 233 + 1 := by
  change (∑ k ∈ Finset.range (233 / 2 + 1), repCount [5, 233] (233 - 2 * k)) =
    (∑ k ∈ Finset.range (233 / 2 + 1), repCount [5] (233 - 2 * k)) + 1
  have hdiv : 233 / 2 = 116 := by norm_num
  rw [hdiv]
  let F := fun k : ℕ => repCount [5, 233] (233 - 2 * k)
  let G := fun k : ℕ => repCount [5] (233 - 2 * k)
  have h0 : F 0 = G 0 + 1 := by
    dsimp [F, G]
    simpa using repCount5_5233_233
  have hrest : ∀ k ∈ Finset.range 116, F (k + 1) = G (k + 1) := by
    intro k hk
    dsimp [F, G]
    have hlt : 233 - 2 * (k + 1) < 233 := by
      have : k < 116 := Finset.mem_range.mp hk
      omega
    exact repCount5_5233_lt hlt
  calc
    (∑ k ∈ Finset.range (116 + 1), F k) = (∑ k ∈ Finset.range 116, F (k + 1)) + F 0 := by
      rw [Finset.sum_range_succ']
    _ = (∑ k ∈ Finset.range 116, G (k + 1)) + (G 0 + 1) := by
      rw [Finset.sum_congr rfl hrest, h0]
    _ = ((∑ k ∈ Finset.range 116, G (k + 1)) + G 0) + 1 := by omega
    _ = (∑ k ∈ Finset.range (116 + 1), G k) + 1 := by
      rw [Finset.sum_range_succ' (f := G) (n := 116)]

lemma repCount25233_ge24 (n : ℕ) (hn : 232 ≤ n) : 24 ≤ repCount [2, 5, 233] n := by
  by_cases h : 234 ≤ n
  · exact le_trans (repCount25_ge24 n h) (repCount25_le_25233 n)
  · have hn' : n = 232 ∨ n = 233 := by omega
    rcases hn' with rfl | rfl
    · rw [repCount25_25233_lt (by norm_num : 232 < 233)]
      rw [repCount25_closed, repCount25_mod 2 (by norm_num)]
      norm_num
    · rw [repCount25_25233_233]
      rw [repCount25_closed, repCount25_mod 3 (by norm_num)]
      norm_num

lemma h25_upper : ∀ b : ℤ, repCountZ [2, 5] b ≤ 23 → b ≤ 233 := by
  intro b hb
  by_cases hb0 : 0 ≤ b
  · have hrep : repCount [2, 5] b.toNat ≤ 23 := by
      simpa [repCountZ, hb0] using hb
    have hnot : ¬ 234 ≤ b.toNat := by
      intro hge
      have := repCount25_ge24 b.toNat hge
      omega
    have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
    omega
  · omega

lemma h25233_upper : ∀ b : ℤ, repCountZ [2, 5, 233] b ≤ 23 → b ≤ 231 := by
  intro b hb
  by_cases hb0 : 0 ≤ b
  · have hrep : repCount [2, 5, 233] b.toNat ≤ 23 := by
      simpa [repCountZ, hb0] using hb
    have hnot : ¬ 232 ≤ b.toNat := by
      intro hge
      have := repCount25233_ge24 b.toNat hge
      omega
    have hbcast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
    omega
  · omega

theorem solution : ¬ Audit.A9031.claim_1 := by
  intro h
  have hc := h 23 7 (by decide) 3 10 (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.fib] at hc
  have h1 : pFrob [2, 5] 23 = 233 := by
    unfold pFrob
    apply IsGreatest.csSup_eq
    constructor
    · change repCountZ [2, 5] (233 : ℤ) ≤ 23
      have hv : repCount [2, 5] 233 = 23 := by
        rw [repCount25_closed, repCount25_mod 3 (by norm_num)]
        norm_num
      simpa [repCountZ] using (le_of_eq hv)
    · intro b hb
      exact h25_upper b hb
  have h2 : pFrob [2, 5, 233] 23 = 231 := by
    unfold pFrob
    apply IsGreatest.csSup_eq
    constructor
    · change repCountZ [2, 5, 233] (231 : ℤ) ≤ 23
      have hv : repCount [2, 5, 233] 231 = 23 := by
        rw [repCount25_25233_lt (by norm_num : 231 < 233)]
        rw [repCount25_closed, repCount25_mod 1 (by norm_num)]
        norm_num
      simpa [repCountZ] using (le_of_eq hv)
    · intro b hb
      exact h25233_upper b hb
  rw [h1, h2] at hc
  norm_num at hc

end Sub.S9776
