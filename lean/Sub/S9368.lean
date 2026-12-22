import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9368

open Audit.A7572

lemma geomIco (a b : ℕ) (h : a ≤ b) :
    ∑ t ∈ Finset.Ico a b, (1 / 2 : ℝ) ^ t = 2 * (1 / 2) ^ a - 2 * (1 / 2) ^ b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this
    simp
  | succ k ih =>
    by_cases hk : a ≤ k
    · rw [Finset.sum_Ico_succ_top hk, ih hk]
      rw [pow_succ]
      ring
    · have : a = k + 1 := by omega
      subst this
      simp

lemma sumIcoBounds (y : ℕ → ℝ) (hy : ∀ t, -1 ≤ y t ∧ y t ≤ 1) (a b : ℕ) (h : a ≤ b) :
    -(2 * (1 / 2) ^ a - 2 * (1 / 2) ^ b) ≤ ∑ t ∈ Finset.Ico a b, y t * (1 / 2) ^ t ∧
    ∑ t ∈ Finset.Ico a b, y t * (1 / 2) ^ t ≤ 2 * (1 / 2) ^ a - 2 * (1 / 2) ^ b := by
  constructor
  · have h1 : ∑ t ∈ Finset.Ico a b, (-1 : ℝ) * (1 / 2) ^ t ≤
        ∑ t ∈ Finset.Ico a b, y t * (1 / 2) ^ t := by
      apply Finset.sum_le_sum
      intro t _
      have hpos : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
      have := (hy t).1
      nlinarith
    have h2 : ∑ t ∈ Finset.Ico a b, (-1 : ℝ) * (1 / 2) ^ t =
        -(2 * (1 / 2) ^ a - 2 * (1 / 2) ^ b) := by
      simp only [neg_one_mul, Finset.sum_neg_distrib, geomIco a b h]
    rwa [h2] at h1
  · have h1 : ∑ t ∈ Finset.Ico a b, y t * (1 / 2) ^ t ≤
        ∑ t ∈ Finset.Ico a b, (1 : ℝ) * (1 / 2) ^ t := by
      apply Finset.sum_le_sum
      intro t _
      have hpos : (0 : ℝ) ≤ (1 / 2) ^ t := by positivity
      have := (hy t).2
      nlinarith
    have h2 : ∑ t ∈ Finset.Ico a b, (1 : ℝ) * (1 / 2) ^ t =
        2 * (1 / 2) ^ a - 2 * (1 / 2) ^ b := by
      simp only [one_mul]
      exact geomIco a b h
    rwa [h2] at h1

lemma rowAt_neg {n : ℕ} (p : Rows n) (y : ZPoint n) :
    rowAt p (fun i => -y i) = -rowAt p y := by
  unfold rowAt
  simp only [Int.cast_neg, mul_neg, Finset.sum_neg_distrib]
  split <;> simp

lemma rowAt_flip {n : ℕ} (p : Rows n) (y : ZPoint n) :
    rowAt (p.1, !p.2) y = -rowAt p y := by
  unfold rowAt
  cases hb : p.2 <;> simp [hb]

lemma feasible_neg {n : ℕ} (y : ZPoint n) :
    feasible (fun i => -y i) ↔ feasible y := by
  constructor
  · intro h p
    have h1 := h (p.1, !p.2)
    rw [rowAt_neg, rowAt_flip] at h1
    simpa using h1
  · intro h p
    rw [rowAt_neg]
    have h1 := h (p.1, !p.2)
    rw [rowAt_flip] at h1
    exact h1

lemma feasible_abs {n : ℕ} {y : ZPoint n} (h : feasible y)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    |(∑ i, coefficient S i * (y i : ℝ))| ≤ 1 := by
  have h1 := h (⟨S, hS⟩, true)
  have h2 := h (⟨S, hS⟩, false)
  unfold rowAt at h1 h2
  simp only [ite_true] at h1
  simp at h2
  rw [abs_le]
  constructor <;> linarith

lemma feasible_of_abs {n : ℕ} {y : ZPoint n}
    (h : ∀ S : Finset (Fin n), S.Nonempty →
      |(∑ i, coefficient S i * (y i : ℝ))| ≤ 1) :
    feasible y := by
  intro p
  have h1 := h p.1.1 p.1.2
  unfold rowAt
  split
  · exact le_trans (le_abs_self _) h1
  · have h2 : -(∑ i, coefficient p.1.1 i * (y i : ℝ)) ≤
        |(∑ i, coefficient p.1.1 i * (y i : ℝ))| := neg_le_abs _
    exact le_trans h2 h1

lemma coeffSingleton {n : ℕ} (a i : Fin n) :
    coefficient {a} i = if i.val = a.val then 1
      else if i.val < a.val then (1 / 2 : ℝ) ^ (i.val + 1) else (1 / 2 : ℝ) ^ i.val := by
  unfold coefficient
  simp only [Finset.singleton_nonempty, dif_pos, Finset.min'_singleton,
    Finset.card_singleton]
  by_cases h : i = a
  · subst h
    simp
  · by_cases h2 : i < a
    · have hv : i.val < a.val := h2
      have hne : i.val ≠ a.val := by omega
      simp [h, h2, hv, hne, one_div, inv_pow]
    · have hv : ¬ i.val < a.val := h2
      have hne : i.val ≠ a.val := by
        intro he
        exact h (Fin.ext he)
      simp [h, h2, hv, hne, one_div, inv_pow]

lemma singletonSum {n : ℕ} (y : ZPoint n) (a : Fin n) :
    (∑ i, coefficient {a} i * (y i : ℝ)) =
      ∑ t ∈ Finset.range n, (if t = a.val then 1
        else if t < a.val then (1 / 2 : ℝ) ^ (t + 1) else (1 / 2 : ℝ) ^ t) *
        (if h : t < n then (y ⟨t, h⟩ : ℝ) else 0) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeffSingleton]
  simp only [dif_pos i.isLt]

lemma forward1 {n : ℕ} {y : ZPoint n}
    (hent : ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1) (hfeas : feasible y)
    {j : Fin n} (hj0 : ∀ i, i < j → y i = 0) (hj : y j = 1) :
    ∀ i, j < i → y i = -1 ∨ y i = 0 := by
  intro i hi
  rcases hent i with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    set Y : ℕ → ℝ := fun t => if h : t < n then (y ⟨t, h⟩ : ℝ) else 0 with hY
    have hYb : ∀ t, -1 ≤ Y t ∧ Y t ≤ 1 := by
      intro t
      unfold Y
      split
      · rcases hent ⟨t, ‹t < n›⟩ with h1 | h1 | h1 <;> simp [h1] <;> norm_num
      · norm_num
    have hYj : Y j.val = 1 := by
      unfold Y
      rw [dif_pos j.isLt]
      simp [hj]
    have hYi : Y i.val = 1 := by
      unfold Y
      rw [dif_pos i.isLt]
      simp [h]
    have hvle : (∑ k, coefficient {i} k * (y k : ℝ)) ≤ 1 :=
      le_trans (le_abs_self _) (feasible_abs hfeas {i} (Finset.singleton_nonempty i))
    rw [singletonSum] at hvle
    set F : ℕ → ℝ := fun t => (if t = i.val then 1
      else if t < i.val then (1 / 2 : ℝ) ^ (t + 1) else (1 / 2 : ℝ) ^ t) * Y t with hF
    have hdecomp : (∑ t ∈ Finset.range n, F t) =
        (∑ t ∈ Finset.Ico 0 j.val, F t) + (∑ t ∈ Finset.Ico j.val i.val, F t) +
        F i.val + (∑ t ∈ Finset.Ico (i.val + 1) n, F t) := by
      have hji : j.val ≤ i.val := le_of_lt hi
      have hin : i.val + 1 ≤ n := i.isLt
      rw [Finset.range_eq_Ico]
      rw [← Finset.sum_Ico_consecutive F (Nat.zero_le j.val) (le_trans hji (le_of_lt i.isLt))]
      rw [← Finset.sum_Ico_consecutive F hji (le_of_lt i.isLt)]
      rw [← Finset.sum_Ico_consecutive F (Nat.le_succ i.val) hin]
      have hsing : (∑ t ∈ Finset.Ico i.val (i.val + 1), F t) = F i.val := by
        rw [Finset.sum_Ico_succ_top (le_refl i.val)]
        simp
      rw [hsing]
      ring
    have hP0 : (∑ t ∈ Finset.Ico 0 j.val, F t) = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      rw [Finset.mem_Ico] at ht
      have htn : t < n := lt_trans ht.2 j.isLt
      have hYt : Y t = 0 := by
        unfold Y
        rw [dif_pos htn]
        have hlt : (⟨t, htn⟩ : Fin n) < j := ht.2
        simp [hj0 _ hlt]
      unfold F
      rw [hYt, mul_zero]
    have hP1 : (1 / 2 : ℝ) ^ i.val ≤ ∑ t ∈ Finset.Ico j.val i.val, F t := by
      have hsplit : (∑ t ∈ Finset.Ico j.val i.val, F t) =
          F j.val + ∑ t ∈ Finset.Ico (j.val + 1) i.val, F t := by
        rw [← Finset.sum_Ico_consecutive F (Nat.le_succ j.val) hi]
        congr 1
        rw [Finset.sum_Ico_succ_top (le_refl j.val)]
        simp
      have hFj : F j.val = (1 / 2 : ℝ) ^ (j.val + 1) := by
        unfold F
        rw [hYj, mul_one]
        have h1 : j.val ≠ i.val := by omega
        have h2 : j.val < i.val := hi
        simp [h1, h2]
      have htail : -(2 * (1 / 2) ^ (j.val + 1) - 2 * (1 / 2) ^ i.val) ≤
          ∑ t ∈ Finset.Ico (j.val + 1) i.val, Y t * (1 / 2) ^ t :=
        (sumIcoBounds Y hYb (j.val + 1) i.val hi).1
      have hFeq : (∑ t ∈ Finset.Ico (j.val + 1) i.val, F t) =
          (1 / 2) * ∑ t ∈ Finset.Ico (j.val + 1) i.val, Y t * (1 / 2) ^ t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_Ico] at ht
        unfold F
        have h1 : t ≠ i.val := by omega
        have h2 : t < i.val := ht.2
        simp only [h1, h2, if_false, if_true]
        rw [pow_succ]
        ring
      rw [hsplit, hFj, hFeq]
      have hpos : (0 : ℝ) < (1 / 2) ^ i.val := by positivity
      have hpow : (1 / 2 : ℝ) ^ (j.val + 1) = (1 / 2) * (1 / 2) ^ j.val := by
        rw [pow_succ]
        ring
      linarith
    have hP2 : F i.val = 1 := by
      unfold F
      simp [hYi]
    have hP3 : -((1 / 2 : ℝ) ^ i.val - 2 * (1 / 2) ^ n) ≤
        ∑ t ∈ Finset.Ico (i.val + 1) n, F t := by
      have hFeq : (∑ t ∈ Finset.Ico (i.val + 1) n, F t) =
          ∑ t ∈ Finset.Ico (i.val + 1) n, Y t * (1 / 2) ^ t := by
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_Ico] at ht
        unfold F
        have h1 : t ≠ i.val := by omega
        have h2 : ¬ t < i.val := by omega
        simp only [h1, h2, if_false]
        ring
      rw [hFeq]
      have htail := (sumIcoBounds Y hYb (i.val + 1) n i.isLt).1
      have hpow : (1 / 2 : ℝ) ^ (i.val + 1) = (1 / 2) * (1 / 2) ^ i.val := by
        rw [pow_succ]
        ring
      linarith
    have hsum_eq : (∑ t ∈ Finset.range n, (if t = i.val then 1
        else if t < i.val then (1 / 2 : ℝ) ^ (t + 1) else (1 / 2 : ℝ) ^ t) *
        (if h : t < n then (y ⟨t, h⟩ : ℝ) else 0)) = ∑ t ∈ Finset.range n, F t := rfl
    rw [hsum_eq, hdecomp, hP0, hP2] at hvle
    have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith


lemma splitRange (F : ℕ → ℝ) (a b n : ℕ) (ha : a ≤ b) (hb : b ≤ n) :
    (∑ t ∈ Finset.range n, F t) =
      (∑ t ∈ Finset.Ico 0 a, F t) + (∑ t ∈ Finset.Ico a b, F t) +
      (∑ t ∈ Finset.Ico b n, F t) := by
  rw [Finset.range_eq_Ico]
  rw [← Finset.sum_Ico_consecutive F (Nat.zero_le a) (le_trans ha hb)]
  rw [← Finset.sum_Ico_consecutive F ha hb]
  ring

lemma splitRange1 (F : ℕ → ℝ) (a n : ℕ) (ha : a < n) :
    (∑ t ∈ Finset.range n, F t) =
      (∑ t ∈ Finset.Ico 0 a, F t) + F a + (∑ t ∈ Finset.Ico (a + 1) n, F t) := by
  rw [splitRange F a (a + 1) n (Nat.le_succ a) ha]
  have hsing : (∑ t ∈ Finset.Ico a (a + 1), F t) = F a := by
    rw [Finset.sum_Ico_succ_top (le_refl a)]
    simp
  rw [hsing]

lemma sumHalfLower (Y : ℕ → ℝ) (hYb : ∀ t, -1 ≤ Y t ∧ Y t ≤ 1) (a b : ℕ) (h : a ≤ b) :
    -((1 / 2 : ℝ) ^ a - (1 / 2) ^ b) ≤ ∑ t ∈ Finset.Ico a b, Y t * (1 / 2) ^ (t + 1) := by
  have hFeq : (∑ t ∈ Finset.Ico a b, Y t * (1 / 2) ^ (t + 1)) =
      (1 / 2) * ∑ t ∈ Finset.Ico a b, Y t * (1 / 2) ^ t := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [pow_succ]
    ring
  rw [hFeq]
  have htail := (sumIcoBounds Y hYb a b h).1
  linarith

lemma nat_le_two_pow_pred (n : ℕ) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      norm_num
    · have h3 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
      have h4 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
        rw [pow_succ]
        ring
      have hgoal : k + 1 ≤ 2 ^ k := by omega
      simpa using hgoal


lemma backward1 {n : ℕ} {y : ZPoint n}
    (hent : ∀ i, y i = -1 ∨ y i = 0 ∨ y i = 1)
    {j : Fin n} (hj0 : ∀ i, i < j → y i = 0) (hj : y j = 1)
    (hafter : ∀ i, j < i → y i = -1 ∨ y i = 0) :
    feasible y := by
  have hy_nonpos : ∀ i, i ≠ j → (y i : ℝ) ≤ 0 := by
    intro i hi
    rcases lt_trichotomy i j with h | h | h
    · simp [hj0 i h]
    · exact absurd h hi
    · rcases hafter i h with h1 | h1 <;> simp [h1]
  have hy_le : ∀ i, (y i : ℝ) ≤ 1 := by
    intro i
    rcases hent i with h | h | h <;> simp [h] <;> norm_num
  have hy_ge : ∀ i, (-1 : ℝ) ≤ y i := by
    intro i
    rcases hent i with h | h | h <;> simp [h] <;> norm_num
  apply feasible_of_abs
  intro S hS
  by_cases hcard : S.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    rw [singletonSum]
    set Y : ℕ → ℝ := fun t => if h : t < n then (y ⟨t, h⟩ : ℝ) else 0 with hY
    have hYb : ∀ t, -1 ≤ Y t ∧ Y t ≤ 1 := by
      intro t
      unfold Y
      split
      · exact ⟨hy_ge _, hy_le _⟩
      · norm_num
    have hY_of_lt : ∀ t, t < j.val → Y t = 0 := by
      intro t ht
      unfold Y
      rw [dif_pos (lt_trans ht j.isLt)]
      have hlt : (⟨t, lt_trans ht j.isLt⟩ : Fin n) < j := ht
      simp [hj0 _ hlt]
    have hY_nonpos : ∀ t, j.val < t → Y t ≤ 0 := by
      intro t ht
      unfold Y
      split
      · have hgt : j < (⟨t, ‹t < n›⟩ : Fin n) := ht
        rcases hafter _ hgt with h1 | h1 <;> simp [h1]
      · norm_num
    have hYj : Y j.val = 1 := by
      unfold Y
      rw [dif_pos j.isLt]
      simp [hj]
    set F : ℕ → ℝ := fun t => (if t = a.val then 1
      else if t < a.val then (1 / 2 : ℝ) ^ (t + 1) else (1 / 2 : ℝ) ^ t) * Y t with hF
    have hFpre : ∀ t, t < a.val → F t = Y t * (1 / 2) ^ (t + 1) := by
      intro t ht
      unfold F
      have h1 : t ≠ a.val := by omega
      simp only [h1, ht, if_false, if_true]
      ring
    have hFtail : ∀ t, a.val < t → F t = Y t * (1 / 2) ^ t := by
      intro t ht
      unfold F
      have h1 : t ≠ a.val := by omega
      have h2 : ¬ t < a.val := by omega
      simp only [h1, h2, if_false]
      ring
    have hFa : F a.val = Y a.val := by
      unfold F
      simp
    have hdecomp := splitRange1 F a.val n a.isLt
    have hsum_eq : (∑ t ∈ Finset.range n, (if t = a.val then 1
        else if t < a.val then (1 / 2 : ℝ) ^ (t + 1) else (1 / 2 : ℝ) ^ t) *
        (if h : t < n then (y ⟨t, h⟩ : ℝ) else 0)) = ∑ t ∈ Finset.range n, F t := rfl
    rw [hsum_eq, hdecomp, hFa]
    have hpre_eq : (∑ t ∈ Finset.Ico 0 a.val, F t) =
        ∑ t ∈ Finset.Ico 0 a.val, Y t * (1 / 2) ^ (t + 1) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_Ico] at ht
      exact hFpre t ht.2
    have htail_eq : (∑ t ∈ Finset.Ico (a.val + 1) n, F t) =
        ∑ t ∈ Finset.Ico (a.val + 1) n, Y t * (1 / 2) ^ t := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_Ico] at ht
      exact hFtail t (by omega)
    rw [hpre_eq, htail_eq]
    have htail_bounds := sumIcoBounds Y hYb (a.val + 1) n a.isLt
    have hpow_a : (1 / 2 : ℝ) ^ (a.val + 1) = (1 / 2) * (1 / 2) ^ a.val := by
      rw [pow_succ]
      ring
    have hpow_pos : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
    have hpow_le_one : ∀ k : ℕ, (1 / 2 : ℝ) ^ k ≤ 1 := by
      intro k
      apply pow_le_one₀ (by norm_num) (by norm_num)
    rcases lt_trichotomy a j with haj | haj | haj
    · have hpre0 : (∑ t ∈ Finset.Ico 0 a.val, Y t * (1 / 2) ^ (t + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [Finset.mem_Ico] at ht
        rw [hY_of_lt t (lt_trans ht.2 haj), zero_mul]
      have hYa : Y a.val = 0 := hY_of_lt a.val haj
      have htail_split : (∑ t ∈ Finset.Ico (a.val + 1) n, Y t * (1 / 2) ^ t) =
          (1 / 2) ^ j.val + ∑ t ∈ Finset.Ico (j.val + 1) n, Y t * (1 / 2) ^ t := by
        have h1 : (∑ t ∈ Finset.Ico (a.val + 1) n, Y t * (1 / 2) ^ t) =
            (∑ t ∈ Finset.Ico (a.val + 1) j.val, Y t * (1 / 2) ^ t) +
            (∑ t ∈ Finset.Ico j.val (j.val + 1), Y t * (1 / 2) ^ t) +
            (∑ t ∈ Finset.Ico (j.val + 1) n, Y t * (1 / 2) ^ t) := by
          rw [← Finset.sum_Ico_consecutive _ (by omega : a.val + 1 ≤ j.val)
            (le_trans (Nat.le_succ j.val) j.isLt)]
          rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ j.val) j.isLt]
          ring
        have h2 : (∑ t ∈ Finset.Ico (a.val + 1) j.val, Y t * (1 / 2) ^ t) = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          rw [Finset.mem_Ico] at ht
          rw [hY_of_lt t ht.2, zero_mul]
        have h3 : (∑ t ∈ Finset.Ico j.val (j.val + 1), Y t * (1 / 2) ^ t) =
            (1 / 2) ^ j.val := by
          rw [Finset.sum_Ico_succ_top (le_refl j.val)]
          simp [hYj]
        rw [h1, h2, h3]
        ring
      have htail2_bounds := sumIcoBounds Y hYb (j.val + 1) n j.isLt
      have htail2_nonpos : (∑ t ∈ Finset.Ico (j.val + 1) n, Y t * (1 / 2) ^ t) ≤ 0 := by
        apply Finset.sum_nonpos
        intro t ht
        rw [Finset.mem_Ico] at ht
        exact mul_nonpos_of_nonpos_of_nonneg (hY_nonpos t (by omega)) (by positivity)
      have hpow_j : (1 / 2 : ℝ) ^ (j.val + 1) = (1 / 2) * (1 / 2) ^ j.val := by
        rw [pow_succ]
        ring
      rw [hpre0, hYa, htail_split, abs_le]
      constructor <;> linarith [hpow_pos n, hpow_le_one j.val]
    · subst haj
      have hpre0 : (∑ t ∈ Finset.Ico 0 a.val, Y t * (1 / 2) ^ (t + 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [Finset.mem_Ico] at ht
        rw [hY_of_lt t ht.2, zero_mul]
      have htail_nonpos : (∑ t ∈ Finset.Ico (a.val + 1) n, Y t * (1 / 2) ^ t) ≤ 0 := by
        apply Finset.sum_nonpos
        intro t ht
        rw [Finset.mem_Ico] at ht
        exact mul_nonpos_of_nonpos_of_nonneg (hY_nonpos t (by omega)) (by positivity)
      rw [hpre0, hYj, abs_le]
      constructor <;> linarith [hpow_pos n, hpow_le_one a.val]
    · have hpre_split : (∑ t ∈ Finset.Ico 0 a.val, Y t * (1 / 2) ^ (t + 1)) =
          (1 / 2) ^ (j.val + 1) +
          ∑ t ∈ Finset.Ico (j.val + 1) a.val, Y t * (1 / 2) ^ (t + 1) := by
        have h1 : (∑ t ∈ Finset.Ico 0 a.val, Y t * (1 / 2) ^ (t + 1)) =
            (∑ t ∈ Finset.Ico 0 j.val, Y t * (1 / 2) ^ (t + 1)) +
            (∑ t ∈ Finset.Ico j.val (j.val + 1), Y t * (1 / 2) ^ (t + 1)) +
            (∑ t ∈ Finset.Ico (j.val + 1) a.val, Y t * (1 / 2) ^ (t + 1)) := by
          have hajv : j.val + 1 ≤ a.val := haj
          rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le j.val) (by omega : j.val ≤ a.val)]
          rw [← Finset.sum_Ico_consecutive _ (Nat.le_succ j.val) hajv]
          ring
        have h2 : (∑ t ∈ Finset.Ico 0 j.val, Y t * (1 / 2) ^ (t + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          rw [Finset.mem_Ico] at ht
          rw [hY_of_lt t ht.2, zero_mul]
        have h3 : (∑ t ∈ Finset.Ico j.val (j.val + 1), Y t * (1 / 2) ^ (t + 1)) =
            (1 / 2) ^ (j.val + 1) := by
          rw [Finset.sum_Ico_succ_top (le_refl j.val)]
          simp [hYj]
        rw [h1, h2, h3]
        ring
      have hmid_lower := sumHalfLower Y hYb (j.val + 1) a.val haj
      have hmid_nonpos : (∑ t ∈ Finset.Ico (j.val + 1) a.val,
          Y t * (1 / 2) ^ (t + 1)) ≤ 0 := by
        apply Finset.sum_nonpos
        intro t ht
        rw [Finset.mem_Ico] at ht
        exact mul_nonpos_of_nonpos_of_nonneg (hY_nonpos t (by omega)) (by positivity)
      have htail_nonpos : (∑ t ∈ Finset.Ico (a.val + 1) n, Y t * (1 / 2) ^ t) ≤ 0 := by
        apply Finset.sum_nonpos
        intro t ht
        rw [Finset.mem_Ico] at ht
        exact mul_nonpos_of_nonpos_of_nonneg (hY_nonpos t (by omega)) (by positivity)
      have hYa_bounds : -1 ≤ Y a.val ∧ Y a.val ≤ 0 := by
        constructor
        · exact (hYb a.val).1
        · have h1 : Y a.val = (y a : ℝ) := by
            unfold Y
            rw [dif_pos a.isLt]
          rw [h1]
          exact hy_nonpos a (by omega)
      have hpow_j1_le : (1 / 2 : ℝ) ^ (j.val + 1) ≤ 1 := hpow_le_one _
      rw [hpre_split, abs_le]
      constructor <;> linarith [hpow_pos n]
  · -- card at least two
    have hs2 : 2 ≤ S.card := by
      have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS
      omega
    have hs_le_n : S.card ≤ n := by
      calc S.card ≤ Fintype.card (Fin n) := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
    have hn2 : 2 ≤ n := le_trans hs2 hs_le_n
    set a := S.min' hS with ha
    have haS : a ∈ S := Finset.min'_mem S hS
    have hcoeff : ∀ t : Fin n, coefficient S t =
        if t = a then -1 / (S.card : ℝ)
        else if t ∈ S then 1 / (S.card : ℝ) else -1 / (S.card : ℝ) ^ n := by
      intro t
      unfold coefficient
      simp only [hS, dif_pos, ha]
      by_cases ht : t = a
      · subst ht
        simp [hcard]
      · by_cases htS : t ∈ S
        · simp [ht, htS, hcard]
        · simp [ht, htS, hcard]
    have hdecomp : (∑ i, coefficient S i * (y i : ℝ)) =
        (1 / (S.card : ℝ)) * ((∑ t ∈ S.erase a, (y t : ℝ)) - y a) +
        (-1 / (S.card : ℝ) ^ n) * (∑ t ∈ Sᶜ, (y t : ℝ)) := by
      have h1 : (∑ i, coefficient S i * (y i : ℝ)) =
          (∑ i ∈ S, coefficient S i * (y i : ℝ)) +
          (∑ i ∈ Sᶜ, coefficient S i * (y i : ℝ)) :=
        (Finset.sum_add_sum_compl S _).symm
      have hSsum : (∑ i ∈ S, coefficient S i * (y i : ℝ)) =
          (1 / (S.card : ℝ)) * ((∑ t ∈ S.erase a, (y t : ℝ)) - y a) := by
        have h2 := Finset.sum_erase_add S (fun i => coefficient S i * (y i : ℝ)) haS
        have herase : (∑ i ∈ S.erase a, coefficient S i * (y i : ℝ)) =
            (1 / (S.card : ℝ)) * ∑ t ∈ S.erase a, (y t : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro t ht
          rw [Finset.mem_erase] at ht
          rw [hcoeff t]
          simp [ht.1, ht.2]
        have ha_term : coefficient S a * (y a : ℝ) =
            (1 / (S.card : ℝ)) * (-(y a : ℝ)) := by
          rw [hcoeff a]
          simp
          ring
        rw [← h2, herase, ha_term]
        ring
      have hCsum : (∑ i ∈ Sᶜ, coefficient S i * (y i : ℝ)) =
          (-1 / (S.card : ℝ) ^ n) * (∑ t ∈ Sᶜ, (y t : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t ht
        rw [Finset.mem_compl] at ht
        rw [hcoeff t]
        have hta : t ≠ a := fun h => ht (h ▸ haS)
        simp [hta, ht]
      rw [h1, hSsum, hCsum]
    rw [hdecomp]
    set E : ℝ := ∑ t ∈ S.erase a, (y t : ℝ) with hE
    set C : ℝ := ∑ t ∈ Sᶜ, (y t : ℝ) with hC
    have hcard_erase : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
    have hcard_compl : Sᶜ.card = n - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    have hE_ge : -((S.card : ℝ) - 1) ≤ E := by
      have h1 : (∑ t ∈ S.erase a, (-1 : ℝ)) ≤ E := by
        apply Finset.sum_le_sum
        intro t _
        exact hy_ge t
      simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at h1
      rw [hcard_erase] at h1
      have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at h1
      linarith
    have hE_le_one : E ≤ 1 := by
      have h1 : E ≤ ∑ t ∈ S.erase a, (if t = j then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro t _
        by_cases ht : t = j
        · subst ht
          simp [hy_le t]
        · simp [ht, hy_nonpos t ht]
      have h2 : (∑ t ∈ S.erase a, (if t = j then (1 : ℝ) else 0)) ≤ 1 := by
        rw [Finset.sum_ite_eq' (S.erase a) j (fun _ => (1 : ℝ))]
        split <;> norm_num
      exact le_trans h1 h2
    have hC_ge : -((n : ℝ) - S.card) ≤ C := by
      have h1 : (∑ t ∈ Sᶜ, (-1 : ℝ)) ≤ C := by
        apply Finset.sum_le_sum
        intro t _
        exact hy_ge t
      simp only [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at h1
      rw [hcard_compl] at h1
      have hcast : ((n - S.card : ℕ) : ℝ) = (n : ℝ) - S.card := by
        rw [Nat.cast_sub hs_le_n]
      rw [hcast] at h1
      linarith
    have hC_le_one : C ≤ 1 := by
      have h1 : C ≤ ∑ t ∈ Sᶜ, (if t = j then (1 : ℝ) else 0) := by
        apply Finset.sum_le_sum
        intro t _
        by_cases ht : t = j
        · subst ht
          simp [hy_le t]
        · simp [ht, hy_nonpos t ht]
      have h2 : (∑ t ∈ Sᶜ, (if t = j then (1 : ℝ) else 0)) ≤ 1 := by
        rw [Finset.sum_ite_eq' Sᶜ j (fun _ => (1 : ℝ))]
        split <;> norm_num
      exact le_trans h1 h2
    have hE_nonpos_of_ge : j ≤ a → E ≤ 0 := by
      intro hja
      apply Finset.sum_nonpos
      intro t ht
      rw [Finset.mem_erase] at ht
      apply hy_nonpos
      intro htj
      have hmin : a ≤ t := Finset.min'_le S t ht.2
      omega
    have hC_nonpos_of_mem : j ∈ S → C ≤ 0 := by
      intro hjS
      apply Finset.sum_nonpos
      intro t ht
      rw [Finset.mem_compl] at ht
      apply hy_nonpos
      intro htj
      exact ht (htj ▸ hjS)
    have hsr : (2 : ℝ) ≤ S.card := by exact_mod_cast hs2
    have hsr_pos : (0 : ℝ) < S.card := by linarith
    have hsn_pos : (0 : ℝ) < (S.card : ℝ) ^ n := by positivity
    have hn_le_pow : n ≤ 2 ^ (n - 1) := nat_le_two_pow_pred n
    have hfrac1 : ((n : ℝ) - S.card) / (S.card : ℝ) ^ n ≤ 1 / (S.card : ℝ) := by
      rw [div_le_div_iff₀ hsn_pos hsr_pos]
      have hnat : n - S.card ≤ S.card ^ (n - 1) := by
        calc n - S.card ≤ n := Nat.sub_le n S.card
        _ ≤ 2 ^ (n - 1) := hn_le_pow
        _ ≤ S.card ^ (n - 1) := Nat.pow_le_pow_left hs2 _
      have hcast : ((n : ℝ) - S.card) ≤ (S.card : ℝ) ^ (n - 1) := by
        have h1 : ((n - S.card : ℕ) : ℝ) ≤ ((S.card ^ (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [Nat.cast_sub hs_le_n, Nat.cast_pow] at h1
        exact h1
      calc ((n : ℝ) - S.card) * S.card ≤ (S.card : ℝ) ^ (n - 1) * S.card :=
            mul_le_mul_of_nonneg_right hcast (le_of_lt hsr_pos)
        _ = 1 * (S.card : ℝ) ^ n := by
            rw [one_mul, ← pow_succ]
            congr 1
            omega
    have hfrac2 : (1 : ℝ) / (S.card : ℝ) ^ n ≤ 1 / (S.card : ℝ) := by
      apply one_div_le_one_div_of_le hsr_pos
      calc (S.card : ℝ) = (S.card : ℝ) ^ 1 := by rw [pow_one]
      _ ≤ (S.card : ℝ) ^ n := by
          apply pow_le_pow_right₀ (by linarith) (by omega)
    have hneg : (-1 : ℝ) / (S.card : ℝ) ^ n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hsn_pos)
    have hdiv : ((S.card : ℝ) - 1) / S.card = 1 - 1 / (S.card : ℝ) := by
      field_simp
    have h1s : (1 : ℝ) / (S.card : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hsr
    have hT2_bounds : -(1 / (S.card : ℝ) ^ n) ≤ (-1 / (S.card : ℝ) ^ n) * C ∧
        (-1 / (S.card : ℝ) ^ n) * C ≤ ((n : ℝ) - S.card) / (S.card : ℝ) ^ n := by
      constructor
      · have h1 : (-1 / (S.card : ℝ) ^ n) * C ≥ (-1 / (S.card : ℝ) ^ n) * 1 := by
          exact mul_le_mul_of_nonpos_left hC_le_one hneg
        have h2 : (-1 / (S.card : ℝ) ^ n) * (1 : ℝ) = -(1 / (S.card : ℝ) ^ n) := by ring
        linarith
      · have h1 : (-1 / (S.card : ℝ) ^ n) * C ≤
            (-1 / (S.card : ℝ) ^ n) * (-((n : ℝ) - S.card)) := by
          exact mul_le_mul_of_nonpos_left hC_ge hneg
        have h2 : (-1 / (S.card : ℝ) ^ n) * (-((n : ℝ) - S.card)) =
            ((n : ℝ) - S.card) / (S.card : ℝ) ^ n := by
          field_simp
        linarith
    rcases lt_trichotomy a j with haj | haj | haj
    · have hya : (y a : ℝ) = 0 := by simp [hj0 a haj]
      have hT1_bounds : -(((S.card : ℝ) - 1) / S.card) ≤
          (1 / (S.card : ℝ)) * (E - y a) ∧
          (1 / (S.card : ℝ)) * (E - y a) ≤ 1 / (S.card : ℝ) := by
        rw [hya]
        constructor
        · have h1 : (1 / (S.card : ℝ)) * (E - 0) ≥
              (1 / (S.card : ℝ)) * (-((S.card : ℝ) - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          have h2 : (1 / (S.card : ℝ)) * (-((S.card : ℝ) - 1)) =
              -(((S.card : ℝ) - 1) / S.card) := by field_simp
          linarith
        · have h1 : (1 / (S.card : ℝ)) * (E - 0) ≤ (1 / (S.card : ℝ)) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          simpa using h1
      rw [abs_le]
      constructor <;> linarith [hfrac1, hfrac2, hsr, hdiv, h1s]
    · subst haj
      have hE_nonpos : E ≤ 0 := hE_nonpos_of_ge (le_refl a)
      have hC_nonpos : C ≤ 0 := hC_nonpos_of_mem haS
      have hT2_nonneg : 0 ≤ (-1 / (S.card : ℝ) ^ n) * C := by
        exact mul_nonneg_of_nonpos_of_nonpos hneg hC_nonpos
      have hyj1 : (y a : ℝ) = 1 := by simp [hj]
      have hT1_bounds : (-1 : ℝ) ≤ (1 / (S.card : ℝ)) * (E - y a) ∧
          (1 / (S.card : ℝ)) * (E - y a) ≤ -(1 / (S.card : ℝ)) := by
        rw [hyj1]
        constructor
        · have h1 : (1 / (S.card : ℝ)) * (E - 1) ≥
              (1 / (S.card : ℝ)) * (-((S.card : ℝ) - 1) - 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          have h2 : (1 / (S.card : ℝ)) * (-((S.card : ℝ) - 1) - 1) = -1 := by
            field_simp
            ring
          linarith
        · have h1 : (1 / (S.card : ℝ)) * (E - 1) ≤ (1 / (S.card : ℝ)) * (-1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          have h2 : (1 / (S.card : ℝ)) * (-1 : ℝ) = -(1 / (S.card : ℝ)) := by ring
          linarith
      rw [abs_le]
      constructor <;> linarith [hfrac1, hfrac2, hsr, hdiv, h1s]
    · have hE_nonpos : E ≤ 0 := hE_nonpos_of_ge (le_of_lt haj)
      have hya_bounds : (-1 : ℝ) ≤ y a ∧ (y a : ℝ) ≤ 0 :=
        ⟨hy_ge a, hy_nonpos a (by omega)⟩
      have hT1_bounds : -(((S.card : ℝ) - 1) / S.card) ≤
          (1 / (S.card : ℝ)) * (E - y a) ∧
          (1 / (S.card : ℝ)) * (E - y a) ≤ 1 / (S.card : ℝ) := by
        constructor
        · have h1 : (1 / (S.card : ℝ)) * (E - y a) ≥
              (1 / (S.card : ℝ)) * (-((S.card : ℝ) - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          have h2 : (1 / (S.card : ℝ)) * (-((S.card : ℝ) - 1)) =
              -(((S.card : ℝ) - 1) / S.card) := by field_simp
          linarith
        · have h1 : (1 / (S.card : ℝ)) * (E - y a) ≤ (1 / (S.card : ℝ)) * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
          simpa using h1
      rw [abs_le]
      constructor <;> linarith [hfrac1, hfrac2, hsr, hdiv, h1s]


theorem prove_claim_9 : Audit.A7572.claim_9 := by
  intro n y hent
  constructor
  · intro hfeas
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · right
      have hex : ∃ j, y j ≠ 0 := by
        by_contra h
        push_neg at h
        exact hy0 (funext h)
      set T := Finset.univ.filter (fun i => y i ≠ 0) with hTdef
      have hT : T.Nonempty := by
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      set j := T.min' hT with hjdef
      have hjT : j ∈ T := Finset.min'_mem T hT
      rw [hTdef, Finset.mem_filter] at hjT
      have hjne : y j ≠ 0 := hjT.2
      have hj0 : ∀ i, i < j → y i = 0 := by
        intro i hi
        by_contra hne
        have hiT : i ∈ T :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        have hle : j ≤ i := Finset.min'_le T i hiT
        omega
      rcases hent j with h | h | h
      · refine ⟨j, hj0, Or.inr ⟨h, ?_⟩⟩
        have hfeas' : feasible (fun i => -y i) := (feasible_neg y).mpr hfeas
        have hfwd := forward1 (y := fun i => -y i)
          (by
            intro i
            rcases hent i with h1 | h1 | h1 <;> simp [h1])
          hfeas'
          (by
            intro i hi
            simp [hj0 i hi])
          (by show -y j = 1; omega)
        intro i hi
        rcases hfwd i hi with h1 | h1
        · left
          omega
        · right
          omega
      · exact absurd h hjne
      · exact ⟨j, hj0, Or.inl ⟨h, forward1 hent hfeas hj0 h⟩⟩
  · rintro (rfl | ⟨j, hj0, h | h⟩)
    · apply feasible_of_abs
      intro S hS
      simp
    · exact backward1 hent hj0 h.1 h.2
    · rw [← feasible_neg y]
      apply backward1
      · intro i
        rcases hent i with h1 | h1 | h1 <;> simp [h1]
      · intro i hi
        simp [hj0 i hi]
      · show -y j = 1
        have h1 := h.1
        omega
      · intro i hi
        rcases h.2 i hi with h1 | h1 <;> simp [h1]

end Sub.S9368
