import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9367

open Audit.A3722

lemma two_mul_le (m : ℕ) : 2 * m ≤ 2 ^ m + 1 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; norm_num
    · have h1 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]
      omega

lemma cosetCardAux {m x : ℕ} (hm : 1 ≤ m) (hx : 0 < x)
    (hb : ∀ s : ℕ, 3 * s ≤ m → (2 ^ s + 1) * Nat.gcd x (2 ^ m + 1) < 2 ^ m + 1) :
    (cycCoset 2 (2 ^ m + 1) x).card = 2 * m := by
  set n := 2 ^ m + 1 with hn
  have hn2 : 2 ≤ n := by
    rw [hn]
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have hpow : ((2 : ZMod n)) ^ m = -1 := by
    have h0 : ((n : ℕ) : ZMod n) = 0 := ZMod.natCast_self n
    rw [hn] at h0
    push_cast at h0
    have h1 : ((2 : ZMod n)) ^ m + 1 = 0 := h0
    exact eq_neg_of_add_eq_zero_left h1
  have hper : ∀ q r : ℕ, x * 2 ^ (r + 2 * m * q) % n = x * 2 ^ r % n := by
    intro q r
    have hmod : (x * 2 ^ (r + 2 * m * q) : ℕ) ≡ x * 2 ^ r [MOD n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast
      rw [pow_add, pow_mul]
      have h2 : ((2 : ZMod n)) ^ (2 * m) = 1 := by
        rw [mul_comm 2 m, pow_mul, hpow]
        norm_num
      rw [h2, one_pow, mul_one]
    exact hmod
  have himage : cycCoset 2 n x = (Finset.range (2 * m)).image (fun k => x * 2 ^ k % n) := by
    unfold cycCoset
    ext y
    constructor
    · intro hy
      rw [Finset.mem_image] at hy
      obtain ⟨k, _hk, rfl⟩ := hy
      rw [Finset.mem_image]
      refine ⟨k % (2 * m), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      have hsplit : k = k % (2 * m) + 2 * m * (k / (2 * m)) := by
        rw [Nat.mod_add_div]
      conv_rhs => rw [hsplit]
      exact (hper (k / (2 * m)) (k % (2 * m))).symm
    · intro hy
      rw [Finset.mem_image] at hy
      obtain ⟨k, hk, rfl⟩ := hy
      rw [Finset.mem_image]
      exact ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (two_mul_le m)), rfl⟩
  rw [himage, Finset.card_image_of_injOn, Finset.card_range]
  have key : ∀ k l : ℕ, k < l → l < 2 * m → x * 2 ^ k % n = x * 2 ^ l % n → False := by
    intro k l hlt hl hkl
    clear_value n
    clear hn2 hpow hper himage
    set d := l - k with hd
    have hdpos : 0 < d := by omega
    have hld : l = k + d := by omega
    have hdvd : n ∣ x * 2 ^ k * (2 ^ d - 1) := by
      have hmod : x * 2 ^ k ≡ x * 2 ^ l [MOD n] := hkl
      have hsub := hmod.dvd
      have hge : x * 2 ^ k ≤ x * 2 ^ l := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hnat : n ∣ x * 2 ^ l - x * 2 ^ k := by
        have h2 : ((n : ℤ)) ∣ ((x * 2 ^ l - x * 2 ^ k : ℕ) : ℤ) := by
          rw [Nat.cast_sub hge]
          push_cast
          push_cast at hsub
          exact hsub
        exact Int.natCast_dvd_natCast.mp h2
      have heq : x * 2 ^ l - x * 2 ^ k = x * 2 ^ k * (2 ^ d - 1) := by
        rw [hld, pow_add]
        obtain ⟨e, he⟩ : ∃ e, 2 ^ d = e + 1 := ⟨2 ^ d - 1, by
          have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
          omega⟩
        rw [he]
        simp only [Nat.add_sub_cancel]
        ring_nf
        exact Nat.add_sub_cancel _ _
      rwa [heq] at hnat
    have hcop : Nat.Coprime n (2 ^ k) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right]
      rw [hn]
      exact ⟨2 ^ (m - 1), by
        by_cases hm1 : m = 1
        · subst hm1; norm_num
        · have : 2 ^ m = 2 * 2 ^ (m - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m)]
            rw [pow_succ]
            ring
          omega⟩
    have hdvd2 : n ∣ x * (2 ^ d - 1) := by
      have h := hcop.dvd_of_dvd_mul_left (m := 2 ^ k) (n := x * (2 ^ d - 1)) ?_
      · exact h
      · have heq : 2 ^ k * (x * (2 ^ d - 1)) = x * 2 ^ k * (2 ^ d - 1) := by ring
        rwa [heq]
    set g := Nat.gcd x n with hg
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left n hx
    set n' := n / g with hn'
    have hgn : g * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right x n)
    have hgx : g * (x / g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x n)
    have hn'dvd : n' ∣ 2 ^ d - 1 := by
      have h1 : g * n' ∣ g * ((x / g) * (2 ^ d - 1)) := by
        rw [hgn]
        have heq : g * ((x / g) * (2 ^ d - 1)) = x * (2 ^ d - 1) := by
          rw [← mul_assoc, hgx]
        rwa [heq]
      have h2 : n' ∣ (x / g) * (2 ^ d - 1) :=
        (Nat.mul_dvd_mul_iff_left hgpos).mp h1
      have hcop2 : Nat.Coprime n' (x / g) :=
        (Nat.coprime_div_gcd_div_gcd (m := x) (n := n) hgpos).symm
      exact hcop2.dvd_of_dvd_mul_left h2
    have hn'm : n' ∣ 2 ^ m + 1 := by
      rw [← hn, ← hgn]
      exact Dvd.intro_left g rfl
    have hn'2 : 2 < n' := by
      have h := hb 0 (by omega)
      simp only [pow_zero] at h
      rw [← hgn] at h
      have h2 : (1 + 1) * g < n' * g := by
        rw [mul_comm n' g]
        exact h
      exact Nat.lt_of_mul_lt_mul_right h2
    have ha_d : ((2 : ZMod n')) ^ d = 1 := by
      have h1 : ((2 ^ d - 1 : ℕ) : ZMod n') = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact hn'dvd
      have h2 : (2 : ℕ) ^ d = (2 ^ d - 1) + 1 := by
        have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        omega
      have h3 : ((2 ^ d : ℕ) : ZMod n') = 1 := by
        conv_lhs => rw [h2]
        push_cast
        rw [h1]
        norm_num
      push_cast at h3
      exact h3
    have ha_m : ((2 : ZMod n')) ^ m = -1 := by
      have h1 : ((2 ^ m + 1 : ℕ) : ZMod n') = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact hn'm
      push_cast at h1
      exact eq_neg_of_add_eq_zero_left h1
    set ord := orderOf (2 : ZMod n') with hord
    have hord_d : ord ∣ d := orderOf_dvd_of_pow_eq_one ha_d
    have hord_2m : ord ∣ 2 * m := by
      apply orderOf_dvd_of_pow_eq_one
      rw [mul_comm 2 m, pow_mul, ha_m]
      norm_num
    have hord_not_m : ¬ ord ∣ m := by
      intro h
      have h1 : ((2 : ZMod n')) ^ m = 1 := (orderOf_dvd_iff_pow_eq_one).mp h
      rw [ha_m] at h1
      have h2 : ((2 : ℕ) : ZMod n') = 0 := by
        have h3 : (1 : ZMod n') + 1 = 0 := by linear_combination -h1
        have h4 : ((2 : ℕ) : ZMod n') = 1 + 1 := by norm_num
        rw [h4]
        exact h3
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by norm_num) h2
      omega
    have hord_pos : 0 < ord := by
      rcases Nat.eq_zero_or_pos ord with h | h
      · rw [h] at hord_d
        simp at hord_d
        omega
      · exact h
    have hord_even : 2 ∣ ord := by
      by_contra h
      have hcop3 : Nat.Coprime ord 2 := by
        rw [Nat.coprime_two_right]
        exact Nat.not_even_iff_odd.mp (fun he => h (even_iff_two_dvd.mp he))
      exact hord_not_m (hcop3.dvd_of_dvd_mul_left hord_2m)
    obtain ⟨s, hs⟩ := hord_even
    have hs_pos : 0 < s := by omega
    have hs_dvd_m : s ∣ m := by
      have h : 2 * s ∣ 2 * m := by rwa [← hs]
      exact (Nat.mul_dvd_mul_iff_left (by norm_num)).mp h
    have hs_lt : s < m := by
      have h1 : ord ≤ d := Nat.le_of_dvd hdpos hord_d
      omega
    obtain ⟨q, hq⟩ := hs_dvd_m
    have hq_odd : Odd q := by
      by_contra h
      rw [Nat.not_odd_iff_even] at h
      obtain ⟨r, hr⟩ := h
      apply hord_not_m
      use r
      rw [hq, hr, hs]
      ring
    obtain ⟨r, hr⟩ := hq_odd
    have hr_pos : 1 ≤ r := by
      by_contra h
      interval_cases r
      rw [hr] at hq
      simp at hq
      omega
    have h3s : 3 * s ≤ m := by
      rw [hq, hr]
      calc 3 * s = s * 3 := by ring
      _ ≤ s * (2 * r + 1) := Nat.mul_le_mul_left s (by omega)
    have ha_s : ((2 : ZMod n')) ^ s = -1 := by
      have h1 : ((2 : ZMod n')) ^ (2 * s) = 1 := by
        rw [← hs]
        exact pow_orderOf_eq_one _
      have h2 : ((2 : ZMod n')) ^ m = ((2 : ZMod n')) ^ s := by
        rw [hq, hr]
        have hexp : s * (2 * r + 1) = s + r * (2 * s) := by ring
        rw [hexp, pow_add, mul_comm r (2 * s), pow_mul, h1, one_pow, mul_one]
      rw [ha_m] at h2
      exact h2.symm
    have hn's : n' ∣ 2 ^ s + 1 := by
      have h1 : ((2 ^ s + 1 : ℕ) : ZMod n') = 0 := by
        push_cast
        rw [ha_s]
        norm_num
      rwa [ZMod.natCast_eq_zero_iff] at h1
    have hle : n' ≤ 2 ^ s + 1 := Nat.le_of_dvd (by positivity) hn's
    have hbound := hb s h3s
    rw [← hgn] at hbound
    have hcontra : (2 ^ s + 1) * g < (2 ^ s + 1) * g := by
      apply lt_of_lt_of_le hbound
      rw [mul_comm g n']
      exact Nat.mul_le_mul_right g hle
    exact lt_irrefl _ hcontra

  intro k hk l hl hkl
  simp only [Finset.coe_range, Set.mem_Iio] at hk hl
  change x * 2 ^ k % n = x * 2 ^ l % n at hkl
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key k l hlt hl hkl
  · exact key l k hlt hk hkl.symm

theorem prove_claim_19 : Audit.A3722.claim_19 := by
  intro t x ht
  dsimp only
  intro hx
  have hm : 1 ≤ 4 * t + 2 := by omega
  have hd2eq : 40 * s4_d2 t + 15 = 7 * (2 ^ (4 * t + 2) + 1) := by
    unfold s4_d2
    have hU : 5 * ((2 ^ (4 * t) - 1) / 5) = 2 ^ (4 * t) - 1 := by
      have hmod : 2 ^ (4 * t) % 5 = 1 := by
        have h1 : (16 : ℕ) ≡ 1 [MOD 5] := by decide
        have h2 := h1.pow t
        have h3 : 16 ^ t = 2 ^ (4 * t) := by
          rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
        rw [h3] at h2
        simpa [Nat.ModEq] using h2
      have hbig : 1 ≤ 2 ^ (4 * t) := Nat.one_le_two_pow
      omega
    have h1 : 2 * 2 ^ (4 * t - 1) = 2 ^ (4 * t) := by
      conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 4 * t)]
      rw [pow_succ]
      ring
    have h2 : 2 ^ (4 * t + 2) = 4 * 2 ^ (4 * t) := by
      rw [pow_add]
      norm_num
      ring
    have hbig : 1 ≤ 2 ^ (4 * t) := Nat.one_le_two_pow
    omega
  have hd2big : 128 ≤ s4_d2 t := by
    unfold s4_d2
    have h1 : 128 ≤ 2 ^ (4 * t - 1) := by
      calc 128 = 2 ^ 7 := by norm_num
      _ ≤ 2 ^ (4 * t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hcop3 : Nat.Coprime 3 (2 ^ (4 * t + 2) + 1) := by
    rw [(by norm_num : Nat.Prime 3).coprime_iff_not_dvd]
    intro hdvd
    have hmod : 2 ^ (4 * t + 2) % 3 = 1 := by
      have h1 : (4 : ℕ) ≡ 1 [MOD 3] := by decide
      have h2 := h1.pow (2 * t + 1)
      have h3 : 4 ^ (2 * t + 1) = 2 ^ (4 * t + 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring_nf
      rw [h3] at h2
      simpa [Nat.ModEq] using h2
    omega
  have hcop17 : Nat.Coprime 17 (2 ^ (4 * t + 2) + 1) := by
    rw [(by norm_num : Nat.Prime 17).coprime_iff_not_dvd]
    intro hdvd
    have h0 : ((2 ^ (4 * t + 2) + 1 : ℕ) : ZMod 17) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hexp : 4 * t + 2 = 8 * u + 2 := by omega
      rw [hexp, pow_add, pow_mul] at h0
      have h8 : ((2 : ZMod 17)) ^ 8 = 1 := by decide
      rw [h8, one_pow] at h0
      exact absurd h0 (by decide)
    · have hexp : 4 * t + 2 = 8 * u + 6 := by omega
      rw [hexp, pow_add, pow_mul] at h0
      have h8 : ((2 : ZMod 17)) ^ 8 = 1 := by decide
      rw [h8, one_pow] at h0
      exact absurd h0 (by decide)
  have hcop257 : Nat.Coprime 257 (2 ^ (4 * t + 2) + 1) := by
    rw [(by norm_num : Nat.Prime 257).coprime_iff_not_dvd]
    intro hdvd
    have h0 : ((2 ^ (4 * t + 2) + 1 : ℕ) : ZMod 257) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    have h8 : ((2 : ZMod 257)) ^ 8 = -1 := by decide
    rcases Nat.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hexp : 4 * t + 2 = 8 * u + 2 := by omega
      rw [hexp, pow_add, pow_mul, h8] at h0
      rcases neg_one_pow_eq_or (ZMod 257) u with h | h <;> rw [h] at h0 <;>
        exact absurd h0 (by decide)
    · have hexp : 4 * t + 2 = 8 * u + 6 := by omega
      rw [hexp, pow_add, pow_mul, h8] at h0
      rcases neg_one_pow_eq_or (ZMod 257) u with h | h <;> rw [h] at h0 <;>
        exact absurd h0 (by decide)
  have hcop7 : Nat.Coprime 7 (2 ^ (4 * t + 2) + 1) := by
    rw [(by norm_num : Nat.Prime 7).coprime_iff_not_dvd]
    intro hdvd
    have h0 : ((2 ^ (4 * t + 2) + 1 : ℕ) : ZMod 7) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    have h3 : ((2 : ZMod 7)) ^ 3 = 1 := by decide
    obtain ⟨u, r, hr, ht3⟩ : ∃ u r, r < 3 ∧ t = 3 * u + r :=
      ⟨t / 3, t % 3, Nat.mod_lt _ (by norm_num), by rw [Nat.div_add_mod]⟩
    interval_cases r <;> rw [ht3] at h0
    · have hexp : 4 * (3 * u + 0) + 2 = 3 * (4 * u) + 2 := by ring
      rw [hexp, pow_add, pow_mul, h3, one_pow] at h0
      exact absurd h0 (by decide)
    · have hexp : 4 * (3 * u + 1) + 2 = 3 * (4 * u + 2) + 0 := by ring
      rw [hexp, pow_add, pow_mul, h3, one_pow] at h0
      exact absurd h0 (by decide)
    · have hexp : 4 * (3 * u + 2) + 2 = 3 * (4 * u + 3) + 1 := by ring
      rw [hexp, pow_add, pow_mul, h3, one_pow] at h0
      exact absurd h0 (by decide)
  apply cosetCardAux hm _ _
  · rcases hx with ⟨hx1, _⟩ | rfl | rfl | rfl | rfl
    · omega
    · omega
    · unfold s4_d3
      omega
    · unfold s4_d4
      split <;> omega
    · unfold s4_d5
      split <;> omega
  · intro s hs
    have hs_le : s ≤ 2 * t - 1 := by omega
    have hpow_s : 2 ^ s ≤ 2 ^ (2 * t - 1) := Nat.pow_le_pow_right (by norm_num) hs_le
    have hA : 8 ≤ 2 ^ (2 * t - 1) := by
      calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (2 * t - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hB : 2 ^ (2 * t) = 2 * 2 ^ (2 * t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 * t)]
      rw [pow_succ]
      ring
    have hC : 2 ^ (2 * t + 2) + 2 ^ (2 * t + 1) + 3 = 12 * 2 ^ (2 * t - 1) + 3 := by
      have h1 : 2 ^ (2 * t + 2) = 4 * 2 ^ (2 * t) := by
        rw [pow_add]; norm_num; ring
      have h2 : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by
        rw [pow_add]; norm_num; ring
      omega
    have hD : 2 ^ (4 * t + 2) = 16 * (2 ^ (2 * t - 1)) ^ 2 := by
      have h1 : 2 ^ (4 * t + 2) = 4 * (2 ^ (2 * t)) ^ 2 := by
        rw [← pow_mul]
        ring_nf
      rw [h1, hB]
      ring
    have hred : ∀ a b : ℕ, Nat.gcd x (2 ^ (4 * t + 2) + 1) ∣ a * b →
        Nat.Coprime a (2 ^ (4 * t + 2) + 1) → Nat.gcd x (2 ^ (4 * t + 2) + 1) ∣ b := by
      intro a b hdvd hcop
      exact ((hcop.coprime_dvd_right (Nat.gcd_dvd_right _ _)).symm).dvd_of_dvd_mul_left hdvd
    have hgcd65 : ∀ c : ℕ, x = s4_d2 t - c → c ≤ s4_d2 t →
        Nat.gcd x (2 ^ (4 * t + 2) + 1) ∣ 15 + 40 * c := by
      intro c hxc hc
      have hd1 : Nat.gcd x (2 ^ (4 * t + 2) + 1) ∣ 7 * (2 ^ (4 * t + 2) + 1) :=
        Dvd.dvd.mul_left (Nat.gcd_dvd_right _ _) 7
      have hd2 : Nat.gcd x (2 ^ (4 * t + 2) + 1) ∣ 40 * x :=
        Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) 40
      have heq : 40 * x + (15 + 40 * c) = 7 * (2 ^ (4 * t + 2) + 1) := by
        rw [hxc]
        omega
      have h3 : Nat.gcd x (2 ^ (4 * t + 2) + 1) ∣ 7 * (2 ^ (4 * t + 2) + 1) - 40 * x :=
        Nat.dvd_sub hd1 hd2
      rwa [show 7 * (2 ^ (4 * t + 2) + 1) - 40 * x = 15 + 40 * c by omega] at h3
    rcases hx with ⟨hx1, hx2⟩ | rfl | rfl | rfl | rfl
    · have hgcd : Nat.gcd x (2 ^ (4 * t + 2) + 1) ≤ 12 * 2 ^ (2 * t - 1) + 3 :=
        le_trans (Nat.gcd_le_left _ (by omega)) (by omega)
      calc (2 ^ s + 1) * Nat.gcd x (2 ^ (4 * t + 2) + 1)
          ≤ (2 ^ (2 * t - 1) + 1) * (12 * 2 ^ (2 * t - 1) + 3) := by
            apply Nat.mul_le_mul <;> omega
        _ < 2 ^ (4 * t + 2) + 1 := by
            rw [hD]
            nlinarith [hA]
    · have hgcd : Nat.gcd (s4_d2 t) (2 ^ (4 * t + 2) + 1) ≤ 65 := by
        have h := hgcd65 0 (by simp) (by omega)
        simp at h
        exact le_trans (Nat.le_of_dvd (by norm_num) h) (by norm_num)
      calc (2 ^ s + 1) * Nat.gcd (s4_d2 t) (2 ^ (4 * t + 2) + 1)
          ≤ (2 ^ (2 * t - 1) + 1) * 65 := by
            apply Nat.mul_le_mul <;> omega
        _ < 2 ^ (4 * t + 2) + 1 := by
            rw [hD]
            nlinarith [hA]
    · have hgcd : Nat.gcd (s4_d3 t) (2 ^ (4 * t + 2) + 1) ≤ 65 := by
        have h := hgcd65 6 rfl (by omega)
        norm_num at h
        have hcop51 : Nat.Coprime 51 (2 ^ (4 * t + 2) + 1) := by
          have h51 : (51 : ℕ) = 3 * 17 := by norm_num
          rw [h51]
          exact Nat.Coprime.mul_left hcop3 hcop17
        have h5 : Nat.gcd (s4_d3 t) (2 ^ (4 * t + 2) + 1) ∣ 5 :=
          hred 51 5 (by norm_num at h ⊢; exact h) hcop51
        exact le_trans (Nat.le_of_dvd (by norm_num) h5) (by norm_num)
      calc (2 ^ s + 1) * Nat.gcd (s4_d3 t) (2 ^ (4 * t + 2) + 1)
          ≤ (2 ^ (2 * t - 1) + 1) * 65 := by
            apply Nat.mul_le_mul <;> omega
        _ < 2 ^ (4 * t + 2) + 1 := by
            rw [hD]
            nlinarith [hA]
    · have hgcd : Nat.gcd (s4_d4 t) (2 ^ (4 * t + 2) + 1) ≤ 65 := by
        by_cases ht2 : t = 2
        · subst ht2
          norm_num [s4_d4, s4_d2]
        · have hxc : s4_d4 t = s4_d2 t - 96 := by
            unfold s4_d4
            rw [if_neg ht2]
          have h := hgcd65 96 hxc (by omega)
          norm_num at h
          have hcop771 : Nat.Coprime 771 (2 ^ (4 * t + 2) + 1) := by
            have h771 : (771 : ℕ) = 3 * 257 := by norm_num
            rw [h771]
            exact Nat.Coprime.mul_left hcop3 hcop257
          have h5 : Nat.gcd (s4_d4 t) (2 ^ (4 * t + 2) + 1) ∣ 5 :=
            hred 771 5 (by norm_num at h ⊢; exact h) hcop771
          exact le_trans (Nat.le_of_dvd (by norm_num) h5) (by norm_num)
      calc (2 ^ s + 1) * Nat.gcd (s4_d4 t) (2 ^ (4 * t + 2) + 1)
          ≤ (2 ^ (2 * t - 1) + 1) * 65 := by
            apply Nat.mul_le_mul <;> omega
        _ < 2 ^ (4 * t + 2) + 1 := by
            rw [hD]
            nlinarith [hA]
    · have hgcd : Nat.gcd (s4_d5 t) (2 ^ (4 * t + 2) + 1) ≤ 65 := by
        by_cases ht2 : t = 2
        · subst ht2
          norm_num [s4_d5, s4_d2]
        · have hxc : s4_d5 t = s4_d2 t - 102 := by
            unfold s4_d5
            rw [if_neg ht2]
          have h := hgcd65 102 hxc (by omega)
          norm_num at h
          have hcop63 : Nat.Coprime 63 (2 ^ (4 * t + 2) + 1) := by
            have h63 : (63 : ℕ) = 7 * 9 := by norm_num
            have hcop9 : Nat.Coprime 9 (2 ^ (4 * t + 2) + 1) := by
              have h9 : (9 : ℕ) = 3 * 3 := by norm_num
              rw [h9]
              exact Nat.Coprime.mul_left hcop3 hcop3
            rw [h63]
            exact Nat.Coprime.mul_left hcop7 hcop9
          have h65 : Nat.gcd (s4_d5 t) (2 ^ (4 * t + 2) + 1) ∣ 65 :=
            hred 63 65 (by norm_num at h ⊢; exact h) hcop63
          exact Nat.le_of_dvd (by norm_num) h65
      calc (2 ^ s + 1) * Nat.gcd (s4_d5 t) (2 ^ (4 * t + 2) + 1)
          ≤ (2 ^ (2 * t - 1) + 1) * 65 := by
            apply Nat.mul_le_mul <;> omega
        _ < 2 ^ (4 * t + 2) + 1 := by
            rw [hD]
            nlinarith [hA]

end Sub.S9367
