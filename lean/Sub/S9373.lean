import Mathlib
import Audit.A7572

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9373

open Audit.A7572 Finset

lemma geom_half (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 / (2 : ℝ)) ^ (k + 1) = 1 - (1 / (2 : ℝ)) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h : (1 / (2 : ℝ)) ^ (m + 1) = (1 / 2) * (1 / (2 : ℝ)) ^ m := by
      rw [pow_succ]
      ring
    rw [h]
    ring

lemma lt_two_pow_pred {n i : ℕ} (hi : i < n) : i < 2 ^ (n - 1) := by
  have h := Nat.lt_two_pow_self (n := n - 1)
  omega

lemma not_feasible_of_large {n : ℕ} {y : ZPoint n} (hfeas : feasible y)
    {i : Fin n} (hi : 2 ≤ y i) (hsmall : ∀ j : Fin n, j < i → |y j| ≤ 1) :
    False := by
  classical
  by_cases hopp : ∃ j : Fin n, i < j ∧ y j < 0
  · set S : Finset (Fin n) :=
      insert i (Finset.univ.filter (fun j => i < j ∧ y j < 0)) with hS
    have hiS : i ∈ S := Finset.mem_insert_self i _
    have hmem : ∀ j : Fin n, j ∈ S ↔ j = i ∨ (i < j ∧ y j < 0) := by
      intro j
      rw [hS]
      simp [Finset.mem_insert, Finset.mem_filter]
    have hmin : S.min' ⟨i, hiS⟩ = i := by
      apply le_antisymm
      · exact Finset.min'_le S i hiS
      · apply Finset.le_min'
        intro j hj
        rcases (hmem j).mp hj with rfl | hj
        · exact le_rfl
        · exact le_of_lt hj.1
    obtain ⟨j0, hj0i, hj0neg⟩ := hopp
    have hj0S : j0 ∈ S := (hmem j0).mpr (Or.inr ⟨hj0i, hj0neg⟩)
    have hcard : 2 ≤ S.card := by
      have hsub : ({i, j0} : Finset (Fin n)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hiS
        · exact hj0S
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_pair (ne_of_lt hj0i)] at hle
    set s : ℝ := (S.card : ℝ) with hs
    have hs2 : (2 : ℝ) ≤ s := by rw [hs]; exact_mod_cast hcard
    have hspos : (0 : ℝ) < s := by linarith
    have hcoeff : ∀ j : Fin n, coefficient S j =
        if j = i then -1 / s
        else if j ∈ S then 1 / s
        else -1 / s ^ n := by
      intro j
      unfold coefficient
      rw [dif_pos ⟨i, hiS⟩, hmin, if_neg (by omega : S.card ≠ 1)]
    have hrow := hfeas (⟨S, ⟨i, hiS⟩⟩, false)
    unfold rowAt at hrow
    simp only [Bool.false_eq_true, if_false] at hrow
    have hsum : (∑ j : Fin n, coefficient S j * (y j : ℝ)) =
        (-1 / s) * (y i : ℝ)
          + ∑ j ∈ S.erase i, (1 / s) * (y j : ℝ)
          + ∑ j ∈ Sᶜ, (-1 / s ^ n) * (y j : ℝ) := by
      rw [← Finset.sum_add_sum_compl S (fun j => coefficient S j * (y j : ℝ))]
      congr 1
      · rw [← Finset.add_sum_erase S _ hiS]
        congr 1
        · rw [hcoeff i]
          simp
        · apply Finset.sum_congr rfl
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
          rw [hcoeff j, if_neg hji, if_pos hjS]
      · apply Finset.sum_congr rfl
        intro j hj
        have hjS : j ∉ S := Finset.mem_compl.mp hj
        have hji : j ≠ i := fun h => hjS (h ▸ hiS)
        rw [hcoeff j, if_neg hji, if_neg hjS]
    rw [hsum] at hrow
    -- Each erased element contributes at most -1.
    have herase : ∑ j ∈ S.erase i, (y j : ℝ) ≤ -((S.card - 1 : ℕ) : ℝ) := by
      have h1 : ∑ j ∈ S.erase i, (y j : ℝ) ≤
          ∑ _j ∈ S.erase i, (-1 : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rcases (hmem j).mp hjS with h | h
        · exact absurd h hji
        · have : y j ≤ -1 := by omega
          exact_mod_cast this
      rw [Finset.sum_const, Finset.card_erase_of_mem hiS] at h1
      simpa using h1
    -- The complement sum is at least -i.val.
    have hcompl : -(i.val : ℝ) ≤ ∑ j ∈ Sᶜ, (y j : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not Sᶜ
        (fun j => j < i) (fun j => (y j : ℝ))
      have hlow : -((Sᶜ.filter (fun j => j < i)).card : ℝ) ≤
          ∑ j ∈ Sᶜ.filter (fun j => j < i), (y j : ℝ) := by
        have h1 : ∑ _j ∈ Sᶜ.filter (fun j => j < i), (-1 : ℝ) ≤
            ∑ j ∈ Sᶜ.filter (fun j => j < i), (y j : ℝ) := by
          apply Finset.sum_le_sum
          intro j hj
          have hji : j < i := (Finset.mem_filter.mp hj).2
          have h := hsmall j hji
          rw [abs_le] at h
          exact_mod_cast h.1
        rwa [Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one] at h1
      have hhigh : (0 : ℝ) ≤
          ∑ j ∈ Sᶜ.filter (fun j => ¬ j < i), (y j : ℝ) := by
        apply Finset.sum_nonneg
        intro j hj
        have hjS : j ∉ S := Finset.mem_compl.mp (Finset.mem_filter.mp hj).1
        have hji : ¬ j < i := (Finset.mem_filter.mp hj).2
        by_cases hjeq : j = i
        · exact absurd (hjeq ▸ hiS) hjS
        · have hlt : i < j := lt_of_le_of_ne (le_of_not_gt hji) (Ne.symm hjeq)
          have hnn : ¬ y j < 0 := by
            intro hneg
            exact hjS ((hmem j).mpr (Or.inr ⟨hlt, hneg⟩))
          have : 0 ≤ y j := by omega
          exact_mod_cast this
      have hcardle : (Sᶜ.filter (fun j => j < i)).card ≤ i.val := by
        have hsub : Sᶜ.filter (fun j => j < i) ⊆ Finset.Iio i := by
          intro j hj
          exact Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2
        have := Finset.card_le_card hsub
        rwa [Fin.card_Iio] at this
      have hcardleR : ((Sᶜ.filter (fun j => j < i)).card : ℝ) ≤ i.val := by
        exact_mod_cast hcardle
      linarith [hsplit ▸ add_le_add hlow hhigh]
    -- Assemble the numerical contradiction.
    have hsn : (0 : ℝ) < s ^ n := pow_pos hspos n
    have herase' : ∑ j ∈ S.erase i, (1 / s) * (y j : ℝ) ≤
        -((S.card - 1 : ℕ) : ℝ) / s := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left herase (by positivity : (0 : ℝ) ≤ 1 / s)
      convert h using 1
      ring
    have hcompl' : ∑ j ∈ Sᶜ, (-1 / s ^ n) * (y j : ℝ) ≤ (i.val : ℝ) / s ^ n := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonpos_left hcompl
        (show (-1 / s ^ n : ℝ) ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
      convert h using 1
      ring
    have hcardR : ((S.card - 1 : ℕ) : ℝ) = s - 1 := by
      rw [hs]
      have : 1 ≤ S.card := by omega
      rw [Nat.cast_sub this]
      simp
    have hlt : (i.val : ℝ) / s ^ n < 1 / s := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h => by
        subst h
        exact Fin.elim0 i)
      have hpow : (i.val : ℝ) < s ^ (n - 1) := by
        have h1 : i.val < 2 ^ (n - 1) := lt_two_pow_pred i.isLt
        have h2 : (2 : ℝ) ^ (n - 1) ≤ s ^ (n - 1) :=
          pow_le_pow_left₀ (by norm_num) hs2 _
        have h1R : (i.val : ℝ) < (2 : ℝ) ^ (n - 1) := by exact_mod_cast h1
        linarith
      have hsn_eq : s ^ n = s ^ (n - 1) * s := by
        conv_lhs => rw [← Nat.sub_add_cancel hn1]
        rw [pow_succ]
      rw [hsn_eq, div_lt_iff₀ (by positivity : (0 : ℝ) < s ^ (n - 1) * s)]
      calc (i.val : ℝ) < s ^ (n - 1) := hpow
      _ = 1 / s * (s ^ (n - 1) * s) := by field_simp
    have hyi : (2 : ℝ) ≤ y i := by exact_mod_cast hi
    -- hrow : -((-1/s) * y i + erase + compl) ≤ 1
    have hmain : (1 : ℝ) + 1 / s - (i.val : ℝ) / s ^ n ≤
        -((-1 / s) * (y i : ℝ)
          + ∑ j ∈ S.erase i, (1 / s) * (y j : ℝ)
          + ∑ j ∈ Sᶜ, (-1 / s ^ n) * (y j : ℝ)) := by
      have e1 : (-1 / s) * (y i : ℝ) ≤ -2 / s := by
        have h := mul_le_mul_of_nonpos_left hyi
          (show (-1 / s : ℝ) ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
        convert h using 1
        ring
      rw [hcardR] at herase'
      have hdiv : (2 : ℝ) / s + (s - 1) / s = 1 + 1 / s := by
        have hs0 : s ≠ 0 := ne_of_gt hspos
        field_simp
        ring
      have e1' : (2 : ℝ) / s ≤ -((-1 / s) * (y i : ℝ)) := by
        have h := neg_le_neg e1
        convert h using 1
        ring
      have herase'' : (s - 1) / s ≤
          -(∑ j ∈ S.erase i, (1 / s) * (y j : ℝ)) := by
        have h := neg_le_neg herase'
        convert h using 1
        ring
      have hcompl'' : -((i.val : ℝ) / s ^ n) ≤
          -(∑ j ∈ Sᶜ, (-1 / s ^ n) * (y j : ℝ)) := by linarith [hcompl']
      have hge : (2 : ℝ) / s + (s - 1) / s - (i.val : ℝ) / s ^ n ≤
          -((-1 / s) * (y i : ℝ)
            + ∑ j ∈ S.erase i, (1 / s) * (y j : ℝ)
            + ∑ j ∈ Sᶜ, (-1 / s ^ n) * (y j : ℝ)) := by
        linarith [e1', herase'', hcompl'']
      linarith [hge, hdiv]
    linarith [hrow, hmain, hlt]
  · -- No later negative coordinate: use the singleton row at i.
    push_neg at hopp
    have hrow := hfeas (⟨{i}, by simp⟩, true)
    unfold rowAt at hrow
    simp only [if_true] at hrow
    have hcoeff : ∀ j : Fin n, coefficient {i} j =
        if j = i then 1
        else if j < i then (1 / (2 : ℝ)) ^ (j.val + 1)
        else (1 / (2 : ℝ)) ^ j.val := by
      intro j
      unfold coefficient
      rw [dif_pos (by simp : ({i} : Finset (Fin n)).Nonempty)]
      simp only [Finset.min'_singleton, Finset.card_singleton, if_true]
      by_cases hji : j = i
      · subst hji
        simp
      · by_cases hlt : j < i
        · simp only [if_neg hji, if_pos hlt, div_pow, one_pow]
        · simp only [if_neg hji, if_neg hlt, div_pow, one_pow]
    have hsum : (∑ j : Fin n, coefficient {i} j * (y j : ℝ)) =
        (y i : ℝ)
          + ∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) * (y j : ℝ)
          + ∑ j ∈ Finset.Ioi i, (1 / (2 : ℝ)) ^ j.val * (y j : ℝ) := by
      have hunion : (Finset.univ : Finset (Fin n)) =
          insert i (Finset.Iio i ∪ Finset.Ioi i) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
          Finset.mem_Iio, Finset.mem_Ioi, true_iff]
        rcases lt_trichotomy j i with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      have hdisj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 : j < i := Finset.mem_Iio.mp hj1
        have h2 : i < j := Finset.mem_Ioi.mp hj2
        omega
      have hi_not : i ∉ Finset.Iio i ∪ Finset.Ioi i := by
        simp [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi]
      rw [hunion, Finset.sum_insert hi_not, Finset.sum_union hdisj, ← add_assoc]
      congr 1
      · congr 1
        · rw [hcoeff i]
          simp
        · apply Finset.sum_congr rfl
          intro j hj
          have hlt : j < i := Finset.mem_Iio.mp hj
          rw [hcoeff j, if_neg (ne_of_lt hlt), if_pos hlt]
      · apply Finset.sum_congr rfl
        intro j hj
        have hgt : i < j := Finset.mem_Ioi.mp hj
        rw [hcoeff j, if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt)]
    rw [hsum] at hrow
    have hlow : -(1 - (1 / (2 : ℝ)) ^ i.val) ≤
        ∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) * (y j : ℝ) := by
      have h1 : ∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) * (-1) ≤
          ∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) * (y j : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        have hlt : j < i := Finset.mem_Iio.mp hj
        have h := hsmall j hlt
        rw [abs_le] at h
        have hyj : (-1 : ℝ) ≤ y j := by exact_mod_cast h.1
        exact mul_le_mul_of_nonneg_left hyj (by positivity)
      have hsumIio : ∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) =
          1 - (1 / (2 : ℝ)) ^ i.val := by
        have hbij : ∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) =
            ∑ k ∈ Finset.range i.val, (1 / (2 : ℝ)) ^ (k + 1) := by
          apply Finset.sum_bij (fun j _ => j.val)
          · intro j hj
            have hlt : j < i := Finset.mem_Iio.mp hj
            exact Finset.mem_range.mpr hlt
          · intro a _ b _ hab
            exact Fin.ext hab
          · intro k hk
            have hklt : k < i.val := Finset.mem_range.mp hk
            exact ⟨⟨k, lt_trans hklt i.isLt⟩,
              Finset.mem_Iio.mpr hklt, rfl⟩
          · intro j _
            rfl
        rw [hbij, geom_half]
      have h2 : ∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) * (-1) =
          -(1 - (1 / (2 : ℝ)) ^ i.val) := by
        calc ∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) * (-1)
            = ∑ j ∈ Finset.Iio i, -((1 / (2 : ℝ)) ^ (j.val + 1)) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
          _ = -∑ j ∈ Finset.Iio i, (1 / (2 : ℝ)) ^ (j.val + 1) := by
              rw [Finset.sum_neg_distrib]
          _ = -(1 - (1 / (2 : ℝ)) ^ i.val) := by rw [hsumIio]
      linarith [h1, h2]
    have hhigh : (0 : ℝ) ≤
        ∑ j ∈ Finset.Ioi i, (1 / (2 : ℝ)) ^ j.val * (y j : ℝ) := by
      apply Finset.sum_nonneg
      intro j hj
      have hgt : i < j := Finset.mem_Ioi.mp hj
      have hyj : (0 : ℝ) ≤ y j := by
        have h := hopp j hgt
        exact_mod_cast (by omega : 0 ≤ y j)
      positivity
    have hyi : (2 : ℝ) ≤ y i := by exact_mod_cast hi
    have hpowpos : (0 : ℝ) < (1 / (2 : ℝ)) ^ i.val := by positivity
    linarith [hrow, hlow, hhigh, hyi, hpowpos]

theorem prove_claim_8 : Audit.A7572.claim_8 := by
  intro n y hex hfeas
  obtain ⟨i, hi⟩ := hex
  classical
  set T : Finset (Fin n) := Finset.univ.filter (fun j => 2 ≤ |y j|) with hT
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  set i0 : Fin n := T.min' ⟨i, hiT⟩ with hi0
  have hi0T : i0 ∈ T := Finset.min'_mem T ⟨i, hiT⟩
  have hi0large : 2 ≤ |y i0| := (Finset.mem_filter.mp hi0T).2
  have hsmall : ∀ j : Fin n, j < i0 → |y j| ≤ 1 := by
    intro j hj
    by_contra h
    push_neg at h
    have hjT : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩
    have hle : i0 ≤ j := Finset.min'_le T j hjT
    omega
  rcases (by omega : 2 ≤ y i0 ∨ y i0 < 2) with hpos | hneg
  · exact not_feasible_of_large hfeas hpos hsmall
  · have hle : y i0 ≤ -2 := by
      rcases abs_choice (y i0) with h | h <;> omega
    have hfeas_neg : feasible (-y) := by
      intro p
      have h := hfeas (p.1, !p.2)
      unfold rowAt at h ⊢
      cases hb : p.2 <;> simp [hb, Finset.sum_neg_distrib] at h ⊢ <;> linarith
    have hpos' : 2 ≤ (-y) i0 := by
      simp only [Pi.neg_apply]
      omega
    have hsmall' : ∀ j : Fin n, j < i0 → |(-y) j| ≤ 1 := by
      intro j hj
      simp only [Pi.neg_apply, abs_neg]
      exact hsmall j hj
    exact not_feasible_of_large hfeas_neg hpos' hsmall'

end Sub.S9373
