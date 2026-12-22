import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9374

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

theorem z17_8 : ((2 : ZMod 17)) ^ 8 = 1 := by decide
theorem z17_val : (1 : ZMod 17) * 2 ^ 4 + 1 = 0 := by decide
theorem z17_3 : (3 : ZMod 17) ≠ 0 := by decide
theorem z17_2 : (2 : ZMod 17) ≠ 0 := by decide
theorem z17_pow_ne (d : ℕ) (h1 : 1 ≤ d) (h7 : d ≤ 7) :
    ((2 : ZMod 17)) ^ d ≠ 1 := by
  interval_cases d <;> decide
theorem z3_sq : ((2 : ZMod 3)) ^ 2 = 1 := by decide
theorem z3_ne : (1 : ZMod 3) + 1 ≠ 0 := by decide
theorem z5_pow : ((2 : ZMod 5)) ^ 4 = 1 := by decide
theorem z5_ne : (1 : ZMod 5) + 1 ≠ 0 := by decide
theorem z7_pow : ((2 : ZMod 7)) ^ 3 = 1 := by decide
theorem z7_ne1 : (1 : ZMod 7) * 2 ^ 1 + 1 ≠ 0 := by decide
theorem z7_ne0 : (1 : ZMod 7) * 2 ^ 0 + 1 ≠ 0 := by decide
theorem z7_ne2 : (1 : ZMod 7) * 2 ^ 2 + 1 ≠ 0 := by decide
theorem z13_pow : ((2 : ZMod 13)) ^ 12 = 1 := by decide
theorem z13_ne4 : (1 : ZMod 13) * 2 ^ 4 + 1 ≠ 0 := by decide
theorem z13_ne0 : (1 : ZMod 13) * 2 ^ 0 + 1 ≠ 0 := by decide
theorem z13_ne8 : (1 : ZMod 13) * 2 ^ 8 + 1 ≠ 0 := by decide
theorem z257_pow : ((2 : ZMod 257)) ^ 8 = -1 := by decide
theorem z257_ne_neg : (-1 : ZMod 257) * 2 ^ 4 + 1 ≠ 0 := by decide
theorem z257_ne_pos : (1 : ZMod 257) * 2 ^ 4 + 1 ≠ 0 := by decide
theorem z65537_pow : ((2 : ZMod 65537)) ^ 16 = -1 := by decide
theorem z65537_ne_pos : (1 : ZMod 65537) * 2 ^ 8 ≠ (-1) ^ 2 := by decide
theorem z65537_ne_neg : (-1 : ZMod 65537) * 2 ^ 8 ≠ (-1) ^ 2 := by decide

theorem s5d2_1 : s5_d2 1 = 717 := by decide
theorem s5d3_1 : s5_d3 1 = 693 := by decide
theorem s5d4_1 : s5_d4 1 = 691 := by decide
theorem s5d5_1 : s5_d5 1 = 653 := by decide
theorem s5d4_2 : s5_d4 2 = 183501 := by decide
theorem s5d5_2 : s5_d5 2 = 183117 := by decide
theorem s5d2_2 : s5_d2 2 = 183597 := by decide
theorem s5d3_2 : s5_d3 2 = 183507 := by decide
theorem gcd_717 : Nat.gcd 717 4097 = 1 := by decide
theorem gcd_693 : Nat.gcd 693 4097 = 1 := by decide
theorem gcd_691 : Nat.gcd 691 4097 = 1 := by decide
theorem gcd_653 : Nat.gcd 653 4097 = 1 := by decide
theorem gcd_d2_2 : Nat.gcd 183597 1048577 = 1 := by decide
theorem gcd_d3_2 : Nat.gcd 183507 1048577 = 1 := by decide
theorem gcd_d4_2 : Nat.gcd 183501 1048577 = 1 := by decide
theorem gcd_d5_2 : Nat.gcd 183117 1048577 = 1 := by decide

theorem prove_claim_23 : Audit.A3722.claim_23 := by
  intro t ht
  dsimp only
  set n : ℕ := 2 ^ (8 * t + 4) + 1 with hn
  have hn_big : 4097 ≤ n := by
    rw [hn]
    have h : 2 ^ 12 ≤ 2 ^ (8 * t + 4) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at h ⊢
    omega
  have h17n : 17 ∣ n := by
    have h0 : ((n : ℕ) : ZMod 17) = 0 := by
      rw [hn]
      push_cast
      have hexp : 8 * t + 4 = 8 * t + 4 := rfl
      rw [pow_add, pow_mul]
      rw [z17_8, one_pow]
      exact z17_val
    exact (ZMod.natCast_eq_zero_iff n 17).mp h0
  have hd1eq : 17 * s5_d1 t = 3 * n := by
    unfold s5_d1
    rw [← hn]
    exact Nat.mul_div_cancel' (Dvd.dvd.mul_left h17n 3)
  have hd1pos : 0 < s5_d1 t := by omega
  constructor
  · -- The coset of d1 has exactly 8 elements.
    have himage : cycCoset 2 n (s5_d1 t) =
        (Finset.range 8).image (fun k => s5_d1 t * 2 ^ k % n) := by
      unfold cycCoset
      ext y
      constructor
      · intro hy
        rw [Finset.mem_image] at hy
        obtain ⟨k, _hk, rfl⟩ := hy
        rw [Finset.mem_image]
        refine ⟨k % 8, Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)), ?_⟩
        have hsplit : k = k % 8 + 8 * (k / 8) := by rw [Nat.mod_add_div]
        have h255 : ((255 * s5_d1 t : ℕ) : ZMod n) = 0 := by
          have heq : 255 * s5_d1 t = 45 * n := by omega
          rw [heq]
          push_cast
          simp [ZMod.natCast_self]
        have h256 : (s5_d1 t : ZMod n) * 256 = (s5_d1 t : ZMod n) := by
          have h255' : (255 : ZMod n) * (s5_d1 t : ZMod n) = 0 := by
            push_cast at h255
            convert h255 using 1
          linear_combination h255'
        have hcast : ((s5_d1 t * 2 ^ (k % 8) : ℕ) : ZMod n) =
            ((s5_d1 t * 2 ^ k : ℕ) : ZMod n) := by
          conv_rhs => rw [hsplit]
          push_cast
          rw [pow_add, pow_mul]
          have hpow8 : ((2 : ZMod n)) ^ 8 = 256 := by norm_num
          rw [hpow8]
          have h256pow : ∀ q : ℕ, (s5_d1 t : ZMod n) * (256 : ZMod n) ^ q =
              (s5_d1 t : ZMod n) := by
            intro q
            induction q with
            | zero => simp
            | succ q ih =>
              rw [pow_succ, ← mul_assoc, ih]
              exact h256
          calc (s5_d1 t : ZMod n) * (2 : ZMod n) ^ (k % 8)
              = ((s5_d1 t : ZMod n) * (256 : ZMod n) ^ (k / 8)) *
                  (2 : ZMod n) ^ (k % 8) := by rw [h256pow]
            _ = (s5_d1 t : ZMod n) * (2 : ZMod n) ^ (k % 8) *
                  (256 : ZMod n) ^ (k / 8) := by ring
            _ = (s5_d1 t : ZMod n) *
                  ((2 : ZMod n) ^ (k % 8) * (256 : ZMod n) ^ (k / 8)) := by ring
        exact (ZMod.natCast_eq_natCast_iff _ _ n).mp hcast
      · intro hy
        rw [Finset.mem_image] at hy
        obtain ⟨k, hk, rfl⟩ := hy
        rw [Finset.mem_image]
        exact ⟨k, Finset.mem_range.mpr (by
          have hk8 : k < 8 := Finset.mem_range.mp hk
          omega), rfl⟩
    rw [himage, Finset.card_image_of_injOn, Finset.card_range]
    intro k hk l hl hkl
    simp only [Finset.coe_range, Set.mem_Iio] at hk hl
    by_contra hne
    wlog hlt : k < l generalizing k l with H
    · exact H hkl.symm hl hk (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    -- From the collision, 17 ∣ 3 * (2^l - 2^k).
    have hdvd : n ∣ s5_d1 t * (2 ^ l - 2 ^ k) := by
      have hmod : s5_d1 t * 2 ^ k ≡ s5_d1 t * 2 ^ l [MOD n] := hkl
      have hsub := hmod.dvd
      have hge : s5_d1 t * 2 ^ k ≤ s5_d1 t * 2 ^ l := by
        apply Nat.mul_le_mul_left
        exact Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)
      have hnat : n ∣ s5_d1 t * 2 ^ l - s5_d1 t * 2 ^ k := by
        have h2 : ((n : ℤ)) ∣ ((s5_d1 t * 2 ^ l - s5_d1 t * 2 ^ k : ℕ) : ℤ) := by
          rw [Nat.cast_sub hge]
          push_cast
          push_cast at hsub
          exact hsub
        exact Int.natCast_dvd_natCast.mp h2
      have heq : s5_d1 t * 2 ^ l - s5_d1 t * 2 ^ k =
          s5_d1 t * (2 ^ l - 2 ^ k) := by
        rw [Nat.mul_sub]
      rwa [heq] at hnat
    have h17dvd : 17 ∣ 3 * (2 ^ l - 2 ^ k) := by
      have h1 : 17 * n ∣ 17 * (s5_d1 t * (2 ^ l - 2 ^ k)) :=
        Nat.mul_dvd_mul_left 17 hdvd
      have heq : 17 * (s5_d1 t * (2 ^ l - 2 ^ k)) = n * (3 * (2 ^ l - 2 ^ k)) := by
        rw [← mul_assoc, hd1eq]
        ring
      rw [heq] at h1
      have h2 : n * 17 ∣ n * (3 * (2 ^ l - 2 ^ k)) := by
        rwa [mul_comm n 17]
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < n) h2
    haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
    have h0 : ((3 * (2 ^ l - 2 ^ k) : ℕ) : ZMod 17) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr h17dvd
    have hge2 : 2 ^ k ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (le_of_lt hlt)
    rw [Nat.cast_mul, Nat.cast_sub hge2] at h0
    push_cast at h0
    have hpow_eq : ((2 : ZMod 17)) ^ l = ((2 : ZMod 17)) ^ k := by
      have h3 : (3 : ZMod 17) ≠ 0 := z17_3
      have hsub0 : ((2 : ZMod 17)) ^ l - ((2 : ZMod 17)) ^ k = 0 := by
        exact (mul_eq_zero.mp h0).resolve_left h3
      exact sub_eq_zero.mp hsub0
    obtain ⟨d, hd⟩ : ∃ d, l = k + d ∧ 1 ≤ d ∧ d ≤ 7 :=
      ⟨l - k, by omega, by omega, by omega⟩
    rw [hd.1, pow_add] at hpow_eq
    have h2k : ((2 : ZMod 17)) ^ k ≠ 0 := by
      apply pow_ne_zero
      exact z17_2
    have hd_eq : ((2 : ZMod 17)) ^ d = 1 := by
      have h := mul_left_cancel₀ h2k (a := ((2 : ZMod 17)) ^ k)
        (b := ((2 : ZMod 17)) ^ d) (c := 1)
      apply h
      rw [mul_one]
      exact hpow_eq
    have hd1 : 1 ≤ d := hd.2.1
    have hd7 : d ≤ 7 := hd.2.2
    exact absurd hd_eq (z17_pow_ne d hd1 hd7)
  · intro x hx
    -- Coprimality facts about n, used to bound gcds of the d_i.
    have hcop_prime : ∀ p : ℕ, p.Prime → ((2 : ZMod p) ^ (8 * t + 4) + 1 ≠ 0) →
        Nat.Coprime p n := by
      intro p hp hne
      rw [hp.coprime_iff_not_dvd]
      intro hdvd
      have h0 : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
      rw [hn] at h0
      push_cast at h0
      exact hne h0
    have hcop3 : Nat.Coprime 3 n := by
      apply hcop_prime 3 (by norm_num)
      have hexp : 8 * t + 4 = 2 * (4 * t + 2) := by ring
      rw [hexp, pow_mul, z3_sq, one_pow]
      exact z3_ne
    have hcop5 : Nat.Coprime 5 n := by
      apply hcop_prime 5 (by norm_num)
      have hexp : 8 * t + 4 = 4 * (2 * t + 1) := by ring
      rw [hexp, pow_mul, z5_pow, one_pow]
      exact z5_ne
    have hcop7 : Nat.Coprime 7 n := by
      apply hcop_prime 7 (by norm_num)
      obtain ⟨u, r, hr, ht3⟩ : ∃ u r, r < 3 ∧ t = 3 * u + r :=
        ⟨t / 3, t % 3, Nat.mod_lt _ (by norm_num), by rw [Nat.div_add_mod]⟩
      interval_cases r <;> rw [ht3]
      · have hexp : 8 * (3 * u + 0) + 4 = 3 * (8 * u + 1) + 1 := by ring
        rw [hexp, pow_add, pow_mul, z7_pow, one_pow]
        exact z7_ne1
      · have hexp : 8 * (3 * u + 1) + 4 = 3 * (8 * u + 4) + 0 := by ring
        rw [hexp, pow_add, pow_mul, z7_pow, one_pow]
        exact z7_ne0
      · have hexp : 8 * (3 * u + 2) + 4 = 3 * (8 * u + 6) + 2 := by ring
        rw [hexp, pow_add, pow_mul, z7_pow, one_pow]
        exact z7_ne2
    have hcop13 : Nat.Coprime 13 n := by
      apply hcop_prime 13 (by norm_num)
      obtain ⟨u, r, hr, ht3⟩ : ∃ u r, r < 3 ∧ t = 3 * u + r :=
        ⟨t / 3, t % 3, Nat.mod_lt _ (by norm_num), by rw [Nat.div_add_mod]⟩
      interval_cases r <;> rw [ht3]
      · have hexp : 8 * (3 * u + 0) + 4 = 12 * (2 * u) + 4 := by ring
        rw [hexp, pow_add, pow_mul, z13_pow, one_pow]
        exact z13_ne4
      · have hexp : 8 * (3 * u + 1) + 4 = 12 * (2 * u + 1) + 0 := by ring
        rw [hexp, pow_add, pow_mul, z13_pow, one_pow]
        exact z13_ne0
      · have hexp : 8 * (3 * u + 2) + 4 = 12 * (2 * u + 1) + 8 := by ring
        rw [hexp, pow_add, pow_mul, z13_pow, one_pow]
        exact z13_ne8
    have hcop257 : Nat.Coprime 257 n := by
      apply hcop_prime 257 (by norm_num)
      have hexp : 8 * t + 4 = 8 * t + 4 := rfl
      rw [pow_add, pow_mul]
      rw [z257_pow]
      rcases neg_one_pow_eq_or (ZMod 257) t with h | h <;> rw [h]
      · exact z257_ne_pos
      · exact z257_ne_neg
    have hcop65537 : Nat.Coprime 65537 n := by
      apply hcop_prime 65537 (by norm_num)
      intro h0
      have hpow : ((2 : ZMod 65537)) ^ (8 * t + 4) = -1 :=
        eq_neg_of_add_eq_zero_left h0
      have hsq := congrArg (fun z : ZMod 65537 => z ^ 2) hpow
      have hexp : (8 * t + 4) * 2 = 16 * t + 8 := by ring
      rw [← pow_mul, hexp, pow_add, pow_mul] at hsq
      rw [z65537_pow] at hsq
      rcases neg_one_pow_eq_or (ZMod 65537) t with h | h <;> rw [h] at hsq
      · exact absurd hsq z65537_ne_pos
      · exact absurd hsq z65537_ne_neg
    have hcop45 : Nat.Coprime 45 n := by
      have h45 : (45 : ℕ) = 9 * 5 := by norm_num
      have h9 : Nat.Coprime 9 n := by
        have h9' : (9 : ℕ) = 3 * 3 := by norm_num
        rw [h9']
        exact Nat.Coprime.mul_left hcop3 hcop3
      rw [h45]
      exact Nat.Coprime.mul_left h9 hcop5
    -- Equation for d2 when t ≥ 2.
    have hd2eq : 2 ≤ t → 2176 * s5_d2 t = 381 * n - 765 := by
      intro ht2
      have h128dvd : 128 ∣ s5_d1 t + 45 := by
        have h1 : 128 ∣ 17 * (s5_d1 t + 45) := by
          have heq : 17 * (s5_d1 t + 45) = 3 * 2 ^ (8 * t + 4) + 768 := by
            rw [hn] at hd1eq
            omega
          rw [heq]
          apply Nat.dvd_add
          · have h128 : 128 ∣ 2 ^ (8 * t + 4) := by
              have h : (128 : ℕ) = 2 ^ 7 := by norm_num
              rw [h]
              exact Nat.pow_dvd_pow 2 (by omega)
            exact Dvd.dvd.mul_left h128 3
          · norm_num
        have hcop : Nat.Coprime 128 17 := by norm_num
        exact hcop.dvd_of_dvd_mul_left h1
      have he : 128 * ((s5_d1 t + 45) / 128) = s5_d1 t + 45 :=
        Nat.mul_div_cancel' h128dvd
      have hd2def : s5_d2 t = s5_d1 t - (s5_d1 t + 45) / 128 := by
        unfold s5_d2
        rw [if_neg (by omega : t ≠ 1)]
      have hele : (s5_d1 t + 45) / 128 ≤ s5_d1 t := by
        omega
      omega
    have hd2big : 3 ≤ t → 23130 ≤ s5_d2 t := by
      intro ht3
      have h := hd2eq (by omega)
      have hn28 : 2 ^ 28 ≤ n := by
        rw [hn]
        have hle : 2 ^ 28 ≤ 2 ^ (8 * t + 4) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      norm_num at hn28
      omega
    -- Positivity of x.
    have hxpos : 0 < x := by
      rcases hx with ⟨hx1, _⟩ | rfl | rfl | rfl | rfl
      · omega
      · by_cases ht1 : t = 1
        · subst ht1; rw [s5d2_1]; norm_num
        · have h := hd2eq (by omega)
          omega
      · by_cases ht1 : t = 1
        · subst ht1; rw [s5d3_1]; norm_num
        · have h := hd2eq (by omega)
          unfold s5_d3
          split <;> omega
      · by_cases ht1 : t = 1
        · subst ht1; rw [s5d4_1]; norm_num
        · by_cases ht2 : t = 2
          · subst ht2; rw [s5d4_2]; norm_num
          · have h := hd2big (by omega)
            unfold s5_d4 s5_d3
            simp only [if_neg ht1, if_neg ht2]
            omega
      · by_cases ht1 : t = 1
        · subst ht1; rw [s5d5_1]; norm_num
        · by_cases ht2 : t = 2
          · subst ht2; rw [s5d5_2]; norm_num
          · have h := hd2big (by omega)
            unfold s5_d5 s5_d4 s5_d3
            simp only [if_neg ht1, if_neg ht2]
            omega
    apply cosetCardAux (m := 8 * t + 4) (by omega) hxpos
    intro s hs
    rw [← hn]
    -- Helper: reduction of a gcd divisor by a coprime factor.
    have hred : ∀ a b : ℕ, Nat.gcd x n ∣ a * b → Nat.Coprime a n →
        Nat.gcd x n ∣ b := by
      intro a b hdvd hcop
      exact ((hcop.coprime_dvd_right (Nat.gcd_dvd_right x n)).symm).dvd_of_dvd_mul_left hdvd
    -- Helper: the numerical bound once gcd x n ≤ 4097 and t ≥ 3,
    -- and the small-x bound.
    have hbound4097 : 3 ≤ t → Nat.gcd x n ≤ 4097 →
        (2 ^ s + 1) * Nat.gcd x n < n := by
      intro ht3 hgcd
      have hs_le : s ≤ 4 * t := by omega
      have hw : 2 ^ s ≤ 2 ^ (4 * t) := Nat.pow_le_pow_right (by norm_num) hs_le
      set A : ℕ := 2 ^ t with hA
      have hA8 : 8 ≤ A := by
        rw [hA]
        calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht3
      have hwA : 2 ^ (4 * t) = A ^ 4 := by
        rw [hA, ← pow_mul]
        ring_nf
      have hnA : n = 16 * A ^ 8 + 1 := by
        rw [hn, hA, ← pow_mul]
        ring_nf
      calc (2 ^ s + 1) * Nat.gcd x n ≤ (A ^ 4 + 1) * 4097 := by
            apply Nat.mul_le_mul _ hgcd
            have h := hw
            rw [hwA] at h
            omega
        _ < n := by
            rw [hnA]
            have hA4 : 4096 ≤ A ^ 4 := by
              calc 4096 = 8 ^ 4 := by norm_num
              _ ≤ A ^ 4 := Nat.pow_le_pow_left hA8 4
            have hA4pos : 0 < A ^ 4 := by omega
            have hlt : 4098 * A ^ 4 < (16 * A ^ 4) * A ^ 4 :=
              (Nat.mul_lt_mul_right hA4pos).mpr (by omega)
            have heq : 16 * A ^ 8 = (16 * A ^ 4) * A ^ 4 := by ring
            calc (A ^ 4 + 1) * 4097 = 4097 * A ^ 4 + 4097 := by ring
            _ ≤ 4098 * A ^ 4 + 1 := by omega
            _ < 16 * A ^ 8 + 1 := by omega
    have hsmall_bound : x ≤ 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 2 ^ (4 * t + 1) + 1 →
        (2 ^ s + 1) * Nat.gcd x n < n := by
      intro hxle
      have hgcd : Nat.gcd x n ≤ 7 * 2 ^ (4 * t + 1) + 1 := by
        have h1 : Nat.gcd x n ≤ x := Nat.gcd_le_left n hxpos
        have h2 : 2 ^ (4 * t + 3) + 2 ^ (4 * t + 2) + 2 ^ (4 * t + 1) + 1 =
            7 * 2 ^ (4 * t + 1) + 1 := by
          have e1 : 2 ^ (4 * t + 3) = 4 * 2 ^ (4 * t + 1) := by
            rw [pow_add]; norm_num; ring
          have e2 : 2 ^ (4 * t + 2) = 2 * 2 ^ (4 * t + 1) := by
            rw [pow_add]; norm_num; ring
          omega
        omega
      by_cases ht3 : t ≤ 3
      · interval_cases t
        · have hs4 : s ≤ 4 := by omega
          have hw : 2 ^ s ≤ 16 := by
            calc 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hs4
            _ = 16 := by norm_num
          have hn_eq : n = 4097 := by rw [hn]; norm_num
          rw [hn_eq] at hgcd ⊢
          norm_num at hgcd
          calc (2 ^ s + 1) * Nat.gcd x 4097 ≤ 17 * 225 :=
                Nat.mul_le_mul (by omega) hgcd
          _ < 4097 := by norm_num
        · have hs6 : s ≤ 6 := by omega
          have hw : 2 ^ s ≤ 64 := by
            calc 2 ^ s ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hs6
            _ = 64 := by norm_num
          have hn_eq : n = 1048577 := by rw [hn]; norm_num
          rw [hn_eq] at hgcd ⊢
          norm_num at hgcd
          calc (2 ^ s + 1) * Nat.gcd x 1048577 ≤ 65 * 3585 :=
                Nat.mul_le_mul (by omega) hgcd
          _ < 1048577 := by norm_num
        · have hs9 : s ≤ 9 := by omega
          have hw : 2 ^ s ≤ 512 := by
            calc 2 ^ s ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) hs9
            _ = 512 := by norm_num
          have hn_eq : n = 268435457 := by rw [hn]; norm_num
          rw [hn_eq] at hgcd ⊢
          norm_num at hgcd
          calc (2 ^ s + 1) * Nat.gcd x 268435457 ≤ 513 * 57345 :=
                Nat.mul_le_mul (by omega) hgcd
          _ < 268435457 := by norm_num
      · have ht4 : 4 ≤ t := by omega
        have hs_le : s ≤ 3 * t := by omega
        have hw : 2 ^ s ≤ 2 ^ (3 * t) := Nat.pow_le_pow_right (by norm_num) hs_le
        set A : ℕ := 2 ^ t with hA
        have hA16 : 16 ≤ A := by
          rw [hA]
          calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht4
        have hwA : 2 ^ (3 * t) = A ^ 3 := by
          rw [hA, ← pow_mul]
          ring_nf
        have hBA : 7 * 2 ^ (4 * t + 1) + 1 = 14 * A ^ 4 + 1 := by
          rw [hA]
          have e : 2 ^ (4 * t + 1) = 2 * (2 ^ t) ^ 4 := by
            rw [pow_add, ← pow_mul]
            ring_nf
          rw [e]
          ring
        have hnA : n = 16 * A ^ 8 + 1 := by
          rw [hn, hA, ← pow_mul]
          ring_nf
        rw [hBA] at hgcd
        calc (2 ^ s + 1) * Nat.gcd x n ≤ (A ^ 3 + 1) * (14 * A ^ 4 + 1) := by
              apply Nat.mul_le_mul
              · have h := hw
                rw [hwA] at h
                omega
              · omega
          _ < n := by
              rw [hnA]
              have hA3 : 1 ≤ A ^ 3 := Nat.one_le_pow 3 A (by omega)
              have hA4 : 1 ≤ A ^ 4 := Nat.one_le_pow 4 A (by omega)
              have hA7pos : 0 < A ^ 7 := pow_pos (by omega : 0 < A) 7
              calc (A ^ 3 + 1) * (14 * A ^ 4 + 1)
                  ≤ (2 * A ^ 3) * (15 * A ^ 4) :=
                    Nat.mul_le_mul (by omega) (by omega)
              _ = 30 * A ^ 7 := by ring
              _ < (16 * A) * A ^ 7 :=
                  (Nat.mul_lt_mul_right hA7pos).mpr (by omega)
              _ = 16 * A ^ 8 := by ring
              _ < 16 * A ^ 8 + 1 := by omega
    -- Gcd bound for d_i = d2 - c when t ≥ 3.
    have hgcd_d : ∀ c K : ℕ, 3 ≤ t → x = s5_d2 t - c → c ≤ s5_d2 t →
        Nat.gcd x n ∣ K → 0 < K → K ≤ 4097 → (2 ^ s + 1) * Nat.gcd x n < n := by
      intro c K ht3 hxc hc hdvd hKpos hK
      apply hbound4097 ht3
      exact le_trans (Nat.le_of_dvd hKpos hdvd) hK
    have hdvd_of_c : ∀ c : ℕ, 3 ≤ t → x = s5_d2 t - c → c ≤ s5_d2 t →
        Nat.gcd x n ∣ 765 + 2176 * c := by
      intro c ht3 hxc hc
      have h := hd2eq (by omega)
      have hd1 : Nat.gcd x n ∣ 381 * n :=
        Dvd.dvd.mul_left (Nat.gcd_dvd_right x n) 381
      have hd2 : Nat.gcd x n ∣ 2176 * x :=
        Dvd.dvd.mul_left (Nat.gcd_dvd_left x n) 2176
      have h3 : Nat.gcd x n ∣ 381 * n - 2176 * x := Nat.dvd_sub hd1 hd2
      have heq : 381 * n - 2176 * x = 765 + 2176 * c := by
        rw [hxc]
        omega
      rwa [heq] at h3
    rcases hx with ⟨hx1, hx2⟩ | rfl | rfl | rfl | rfl
    · exact hsmall_bound hx2
    · -- d2
      by_cases ht1 : t = 1
      · subst ht1
        have hs4 : s ≤ 4 := by omega
        have hw : 2 ^ s ≤ 16 := by
          calc 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hs4
          _ = 16 := by norm_num
        have hn_eq : n = 4097 := by rw [hn]; norm_num
        have hgcd_eq : Nat.gcd (s5_d2 1) n = 1 := by
          rw [hn_eq, s5d2_1]
          exact gcd_717
        rw [hgcd_eq, hn_eq]
        omega
      · by_cases ht2 : t = 2
        · subst ht2
          have hs6 : s ≤ 6 := by omega
          have hw : 2 ^ s ≤ 64 := by
            calc 2 ^ s ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hs6
            _ = 64 := by norm_num
          have hn_eq : n = 1048577 := by rw [hn]; norm_num
          have hgcd_eq : Nat.gcd (s5_d2 2) n = 1 := by
            rw [hn_eq, s5d2_2]
            exact gcd_d2_2
          rw [hgcd_eq, hn_eq]
          omega
        · have ht3 : 3 ≤ t := by omega
          have hdvd := hdvd_of_c 0 ht3 (by simp) (by omega)
          simp only [mul_zero, add_zero] at hdvd
          have h17 : Nat.gcd (s5_d2 t) n ∣ 17 :=
            hred 45 17 (by norm_num at hdvd ⊢; exact hdvd) hcop45
          exact hgcd_d 0 17 ht3 (by simp) (by omega) h17 (by norm_num) (by norm_num)
    · -- d3
      by_cases ht1 : t = 1
      · subst ht1
        have hs4 : s ≤ 4 := by omega
        have hw : 2 ^ s ≤ 16 := by
          calc 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hs4
          _ = 16 := by norm_num
        have hn_eq : n = 4097 := by rw [hn]; norm_num
        have hgcd_eq : Nat.gcd (s5_d3 1) n = 1 := by
          rw [hn_eq, s5d3_1]
          exact gcd_693
        rw [hgcd_eq, hn_eq]
        omega
      · by_cases ht2 : t = 2
        · subst ht2
          have hs6 : s ≤ 6 := by omega
          have hw : 2 ^ s ≤ 64 := by
            calc 2 ^ s ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hs6
            _ = 64 := by norm_num
          have hn_eq : n = 1048577 := by rw [hn]; norm_num
          have hgcd_eq : Nat.gcd (s5_d3 2) n = 1 := by
            rw [hn_eq, s5d3_2]
            exact gcd_d3_2
          rw [hgcd_eq, hn_eq]
          omega
        · have ht3 : 3 ≤ t := by omega
          have hxc : s5_d3 t = s5_d2 t - 90 := by
            unfold s5_d3
            rw [if_neg (by omega : t ≠ 1)]
          have hdvd := hdvd_of_c 90 ht3 hxc (by have h := hd2big ht3; omega)
          norm_num at hdvd
          have hcop : Nat.Coprime 11565 n := by
            have h11565 : (11565 : ℕ) = 45 * 257 := by norm_num
            rw [h11565]
            exact Nat.Coprime.mul_left hcop45 hcop257
          have h17 : Nat.gcd (s5_d3 t) n ∣ 17 :=
            hred 11565 17 (by norm_num at hdvd ⊢; exact hdvd) hcop
          exact hgcd_d 90 17 ht3 hxc (by have h := hd2big ht3; omega) h17 (by norm_num) (by norm_num)
    · -- d4
      by_cases ht1 : t = 1
      · subst ht1
        have hs4 : s ≤ 4 := by omega
        have hw : 2 ^ s ≤ 16 := by
          calc 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hs4
          _ = 16 := by norm_num
        have hn_eq : n = 4097 := by rw [hn]; norm_num
        have hgcd_eq : Nat.gcd (s5_d4 1) n = 1 := by
          rw [hn_eq, s5d4_1]
          exact gcd_691
        rw [hgcd_eq, hn_eq]
        omega
      · by_cases ht2 : t = 2
        · subst ht2
          have hs6 : s ≤ 6 := by omega
          have hw : 2 ^ s ≤ 64 := by
            calc 2 ^ s ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hs6
            _ = 64 := by norm_num
          have hn_eq : n = 1048577 := by rw [hn]; norm_num
          have hgcd_eq : Nat.gcd (s5_d4 2) n = 1 := by
            rw [hn_eq, s5d4_2]
            exact gcd_d4_2
          rw [hgcd_eq, hn_eq]
          omega
        · have ht3 : 3 ≤ t := by omega
          have hxc : s5_d4 t = s5_d2 t - 23040 := by
            unfold s5_d4 s5_d3
            simp only [if_neg (by omega : t ≠ 1), if_neg (by omega : t ≠ 2)]
            have h := hd2big ht3
            omega
          have hdvd := hdvd_of_c 23040 ht3 hxc (by have h := hd2big ht3; omega)
          norm_num at hdvd
          have hcop : Nat.Coprime 2949165 n := by
            have hfact : (2949165 : ℕ) = 45 * 65537 := by norm_num
            rw [hfact]
            exact Nat.Coprime.mul_left hcop45 hcop65537
          have h17 : Nat.gcd (s5_d4 t) n ∣ 17 :=
            hred 2949165 17 (by norm_num at hdvd ⊢; exact hdvd) hcop
          exact hgcd_d 23040 17 ht3 hxc (by have h := hd2big ht3; omega) h17 (by norm_num) (by norm_num)
    · -- d5
      by_cases ht1 : t = 1
      · subst ht1
        have hs4 : s ≤ 4 := by omega
        have hw : 2 ^ s ≤ 16 := by
          calc 2 ^ s ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hs4
          _ = 16 := by norm_num
        have hn_eq : n = 4097 := by rw [hn]; norm_num
        have hgcd_eq : Nat.gcd (s5_d5 1) n = 1 := by
          rw [hn_eq, s5d5_1]
          exact gcd_653
        rw [hgcd_eq, hn_eq]
        omega
      · by_cases ht2 : t = 2
        · subst ht2
          have hs6 : s ≤ 6 := by omega
          have hw : 2 ^ s ≤ 64 := by
            calc 2 ^ s ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hs6
            _ = 64 := by norm_num
          have hn_eq : n = 1048577 := by rw [hn]; norm_num
          have hgcd_eq : Nat.gcd (s5_d5 2) n = 1 := by
            rw [hn_eq, s5d5_2]
            exact gcd_d5_2
          rw [hgcd_eq, hn_eq]
          omega
        · have ht3 : 3 ≤ t := by omega
          have hxc : s5_d5 t = s5_d2 t - 23130 := by
            unfold s5_d5 s5_d4 s5_d3
            simp only [if_neg (by omega : t ≠ 1), if_neg (by omega : t ≠ 2)]
            have h := hd2big ht3
            omega
          have hdvd := hdvd_of_c 23130 ht3 hxc (by have h := hd2big ht3; omega)
          norm_num at hdvd
          have hcop : Nat.Coprime 12285 n := by
            have hfact : (12285 : ℕ) = 45 * 7 * 13 * 3 := by norm_num
            rw [hfact]
            exact Nat.Coprime.mul_left
              (Nat.Coprime.mul_left (Nat.Coprime.mul_left hcop45 hcop7) hcop13) hcop3
          have h4097 : Nat.gcd (s5_d5 t) n ∣ 4097 :=
            hred 12285 4097 (by norm_num at hdvd ⊢; exact hdvd) hcop
          exact hgcd_d 23130 4097 ht3 hxc (by have h := hd2big ht3; omega) h4097 (by norm_num) le_rfl

end Sub.S9374
