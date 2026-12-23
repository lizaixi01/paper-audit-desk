import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9441

open Audit.A3722 Finset

theorem auxSigned {m x y k : ℕ} (hm : 0 < m) (hy : y = (x * 2 ^ k) % (2 ^ m + 1)) :
    ∃ j ≤ m, (y : ℤ) ≡ (x : ℤ) * 2 ^ j [ZMOD (2 ^ m + 1 : ℕ)] ∨
      (y : ℤ) ≡ -((x : ℤ) * 2 ^ j) [ZMOD (2 ^ m + 1 : ℕ)] := by
  set n : ℕ := 2 ^ m + 1 with hn
  have hmod : (y : ℤ) ≡ (x : ℤ) * 2 ^ k [ZMOD n] := by
    rw [hy]
    have h := Int.mod_modEq ((x : ℤ) * 2 ^ k) (n : ℤ)
    have e : (((x * 2 ^ k) % n : ℕ) : ℤ) = ((x : ℤ) * 2 ^ k) % (n : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Int.ofNat_mod_ofNat]
    rw [e]
    exact h
  have htwo : (2 : ℤ) ^ m ≡ -1 [ZMOD n] := by
    have h : (2 : ℤ) ^ m = n - 1 := by
      rw [hn]
      push_cast
      ring
    rw [h]
    exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  have hper : (2 : ℤ) ^ (2 * m) ≡ 1 [ZMOD n] := by
    have h := htwo.pow 2
    have e1 : ((2 : ℤ) ^ m) ^ 2 = (2 : ℤ) ^ (2 * m) := by ring
    rw [e1] at h
    simpa using h
  obtain ⟨q, r, hk, hr⟩ : ∃ q r, k = q * (2 * m) + r ∧ r < 2 * m :=
    ⟨k / (2 * m), k % (2 * m), by rw [mul_comm (k / (2 * m)) (2 * m)]; exact (Nat.div_add_mod k (2 * m)).symm, Nat.mod_lt _ (by omega)⟩
  have hpow : (2 : ℤ) ^ k ≡ (2 : ℤ) ^ r [ZMOD n] := by
    rw [hk, pow_add, pow_mul']
    have h := hper.pow q
    calc ((2 : ℤ) ^ (2 * m)) ^ q * (2 : ℤ) ^ r
        ≡ (1 : ℤ) ^ q * (2 : ℤ) ^ r [ZMOD n] :=
          Int.ModEq.mul h (Int.ModEq.refl _)
      _ = (2 : ℤ) ^ r := by simp
  have hxr : (y : ℤ) ≡ (x : ℤ) * 2 ^ r [ZMOD n] :=
    hmod.trans (Int.ModEq.mul (Int.ModEq.refl _) hpow)
  by_cases hrle : r ≤ m
  · exact ⟨r, hrle, Or.inl hxr⟩
  · obtain ⟨j, hj, hjm⟩ : ∃ j, r = m + j ∧ j < m :=
      ⟨r - m, by omega, by omega⟩
    refine ⟨j, hjm.le, Or.inr ?_⟩
    refine hxr.trans ?_
    rw [hj, pow_add]
    have h := Int.ModEq.mul htwo (Int.ModEq.refl ((2 : ℤ) ^ j))
    calc (x : ℤ) * ((2 : ℤ) ^ m * (2 : ℤ) ^ j)
        ≡ (x : ℤ) * ((-1) * (2 : ℤ) ^ j) [ZMOD n] :=
          Int.ModEq.mul (Int.ModEq.refl _) h
      _ = -((x : ℤ) * (2 : ℤ) ^ j) := by ring

theorem auxCosetPos {m x y k : ℕ} (hm : 0 < m) (hx : x < 2 ^ m + 1) (hxpos : 0 < x)
    (hy : y = (x * 2 ^ k) % (2 ^ m + 1)) : 0 < y := by
  by_contra hy0
  push_neg at hy0
  have hy0' : y = 0 := by omega
  have hdvd : (2 ^ m + 1) ∣ x * 2 ^ k := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← hy, hy0']
  have hcop : Nat.Coprime (2 ^ m + 1) (2 ^ k) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact ⟨2 ^ (m - 1), by
      have h : 2 ^ m = 2 * 2 ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      omega⟩
  have hnx : (2 ^ m + 1) ∣ x := hcop.dvd_of_dvd_mul_right hdvd
  have hle : 2 ^ m + 1 ≤ x := Nat.le_of_dvd hxpos hnx
  omega

theorem auxLeaderThird {m x : ℕ} (hm : 0 < m) (hxpos : 0 < x)
    (hxn : x < 2 ^ m + 1) (h3 : 3 * x = 2 ^ m + 1) :
    isCosetLeader 2 (2 ^ m + 1) x := by
  refine ⟨hxn, ?_⟩
  intro y hy
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, hk, hy_eq⟩ : ∃ k, k < 2 ^ m + 1 ∧ y = (x * 2 ^ k) % (2 ^ m + 1) := by
    unfold cycCoset at hy
    rw [Finset.mem_image] at hy
    obtain ⟨k, hk, hk_eq⟩ := hy
    rw [Finset.mem_range] at hk
    exact ⟨k, hk, hk_eq.symm⟩
  have hypos : 0 < y := auxCosetPos hm hxn hxpos hy_eq
  obtain ⟨j, hjle, hjsign⟩ := auxSigned (m := m) (x := x) (y := y) (k := k) hm hy_eq
  have hdvd : (x : ℤ) ∣ (y : ℤ) := by
    rcases hjsign with hsign | hsign
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hsign
      refine ⟨(2 : ℤ) ^ j - 3 * q, ?_⟩
      have h3z : ((2 ^ m + 1 : ℕ) : ℤ) = 3 * (x : ℤ) := by
        exact_mod_cast h3.symm
      rw [h3z] at hq
      linarith [hq]
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hsign
      refine ⟨-((2 : ℤ) ^ j) - 3 * q, ?_⟩
      have h3z : ((2 ^ m + 1 : ℕ) : ℤ) = 3 * (x : ℤ) := by
        exact_mod_cast h3.symm
      rw [h3z] at hq
      linarith [hq]
  have hdvd_nat : x ∣ y := by exact_mod_cast hdvd
  have hle : x ≤ y := Nat.le_of_dvd hypos hdvd_nat
  omega

theorem auxLeaderS3 {t x D : ℕ} (ht : 5 ≤ t) (hxpos : 0 < x)
    (hD : D = 3 ∨ D = 15 ∨ D = 51 ∨ D = 63)
    (h6 : 6 * x + D = 2 ^ (2 * t + 1) + 1) :
    isCosetLeader 2 (2 ^ (2 * t + 1) + 1) x := by
  set m : ℕ := 2 * t + 1 with hmdef
  set n : ℕ := 2 ^ m + 1 with hndef
  have hm11 : 11 ≤ m := by omega
  have hn2049 : 2049 ≤ n := by
    have h : (2 : ℕ) ^ 11 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm11
    omega
  have hDpos : 0 < D := by rcases hD with rfl | rfl | rfl | rfl <;> norm_num
  have hDle : D ≤ 63 := by rcases hD with rfl | rfl | rfl | rfl <;> norm_num
  have hxlt : x < n := by omega
  refine ⟨hxlt, ?_⟩
  intro y hy
  by_contra hlt
  push_neg at hlt
  obtain ⟨k, hk, hy_eq⟩ : ∃ k, k < n ∧ y = (x * 2 ^ k) % n := by
    unfold cycCoset at hy
    rw [Finset.mem_image] at hy
    obtain ⟨k, hk, hk_eq⟩ := hy
    rw [Finset.mem_range] at hk
    exact ⟨k, hk, hk_eq.symm⟩
  obtain ⟨j, hjle, hjsign⟩ := auxSigned (m := m) (x := x) (y := y) (k := k)
    (by omega) hy_eq
  obtain ⟨eps, q, heps, hyeq⟩ : ∃ eps q : ℤ, (eps = 1 ∨ eps = -1) ∧
      (y : ℤ) = eps * (x : ℤ) * 2 ^ j + q * (n : ℤ) := by
    rcases hjsign with hsign | hsign
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hsign
      refine ⟨1, -q, Or.inl rfl, ?_⟩
      have hn_cast : ((n : ℕ) : ℤ) = ((2 ^ m + 1 : ℕ) : ℤ) := rfl
      rw [hn_cast]
      linarith [hq]
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hsign
      refine ⟨-1, -q, Or.inr rfl, ?_⟩
      have hn_cast : ((n : ℕ) : ℤ) = ((2 ^ m + 1 : ℕ) : ℤ) := rfl
      rw [hn_cast]
      linarith [hq]
  have hnz : (2049 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn2049
  have hxz : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hxpos
  have hyz : (0 : ℤ) ≤ (y : ℤ) := by positivity
  have hyltz : (y : ℤ) < (x : ℤ) := by exact_mod_cast hlt
  have hDz : (0 : ℤ) < (D : ℤ) ∧ (D : ℤ) ≤ 63 :=
    ⟨by exact_mod_cast hDpos, by exact_mod_cast hDle⟩
  have hDzle : (D : ℤ) ≤ 63 := by exact_mod_cast hDle
  have h6z : 6 * (x : ℤ) + (D : ℤ) = (n : ℤ) := by
    have h := congrArg (fun a : ℕ => (a : ℤ)) h6
    push_cast at h
    have hn_eq : n = 2 ^ (2 * t + 1) + 1 := rfl
    rw [hn_eq]
    push_cast
    linarith [h]
  have h6ylt : 6 * (y : ℤ) < (n : ℤ) := by linarith [hyltz, h6z, hDz.1]
  by_cases hsmall : j ≤ m - 6
  · -- small exponent: 6y + eps * 2^j * D = Q * n with |2^j * D| < n
    set P : ℤ := (2 : ℤ) ^ j * (D : ℤ) with hPdef
    have hPpos : 0 < P := by positivity
    have hPlt : P < (n : ℤ) := by
      have hpow : (2 : ℤ) ^ j ≤ (2 : ℤ) ^ (m - 6) := by
        apply pow_le_pow_right₀ (by norm_num) hsmall
      have hple : P ≤ 63 * (2 : ℤ) ^ (m - 6) := by
        rw [hPdef]
        calc (2 : ℤ) ^ j * (D : ℤ) ≤ (2 : ℤ) ^ (m - 6) * 63 :=
              mul_le_mul hpow hDzle hDz.1.le (by positivity)
          _ = 63 * (2 : ℤ) ^ (m - 6) := by ring
      have h64 : (64 : ℤ) * (2 : ℤ) ^ (m - 6) = (2 : ℤ) ^ m := by
        have h : (64 : ℤ) = (2 : ℤ) ^ 6 := by norm_num
        rw [h, ← pow_add, show 6 + (m - 6) = m by omega]
      have hnz_eq : (n : ℤ) = (2 : ℤ) ^ m + 1 := by
        rw [hndef]
        push_cast
        ring
      have hpowpos : (0 : ℤ) < (2 : ℤ) ^ (m - 6) := by positivity
      linarith [hple, h64, hnz_eq, hpowpos]
    set Q : ℤ := eps * (2 : ℤ) ^ j + 6 * q with hQdef
    have hE6 : 6 * (y : ℤ) + eps * P = Q * (n : ℤ) := by
      rw [hPdef, hQdef]
      linear_combination 6 * hyeq + eps * (2 : ℤ) ^ j * h6z
    rcases heps with rfl | rfl
    · -- eps = 1
      have hQ : Q = 1 := by
        by_contra hQne
        rcases lt_trichotomy Q 1 with hQlt | hQeq | hQgt
        · have hQn : Q * (n : ℤ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (by omega) (by linarith)
          simp only [one_mul] at hE6
          linarith [hE6, hQn, hPpos, hyz]
        · exact hQne hQeq
        · have hQn : 2 * (n : ℤ) ≤ Q * (n : ℤ) :=
            mul_le_mul_of_nonneg_right (by omega) (by linarith)
          simp only [one_mul] at hE6
          linarith [hE6, hQn, hPlt, h6ylt]
      rw [hQ] at hE6
      simp only [one_mul] at hE6
      by_cases hj0 : j = 0
      · rw [hj0] at hPdef
        simp at hPdef
        linarith [hE6, h6z, hyltz, hPdef]
      · have hPeven : Even P := by
          rw [hPdef]
          obtain ⟨a, ha⟩ : ∃ a, j = a + 1 := ⟨j - 1, by omega⟩
          rw [ha, pow_succ]
          exact ⟨(2 : ℤ) ^ a * (D : ℤ), by ring⟩
        have hneven : Even (n : ℤ) := by
          rw [← hE6]
          exact Even.add ⟨3 * (y : ℤ), by ring⟩ hPeven
        have hnodd : Odd (n : ℤ) := by
          rw [hndef]
          push_cast
          exact ⟨(2 : ℤ) ^ (m - 1), by
            have h : (2 : ℤ) ^ m = 2 * (2 : ℤ) ^ (m - 1) := by
              rw [← pow_succ', show m - 1 + 1 = m by omega]
            linarith [h]⟩
        obtain ⟨a, ha⟩ := hneven
        obtain ⟨b, hb⟩ := hnodd
        omega
    · -- eps = -1
      have hQ : Q = 0 := by
        by_contra hQne
        rcases lt_trichotomy Q 0 with hQlt | hQeq | hQgt
        · have hQn : Q * (n : ℤ) ≤ -(n : ℤ) := by
            have h := mul_le_mul_of_nonneg_right (show Q ≤ -1 by omega)
              (show (0 : ℤ) ≤ (n : ℤ) by linarith)
            linarith [h]
          simp only [neg_mul, one_mul] at hE6
          linarith [hE6, hQn, hPlt, hyz]
        · exact hQne hQeq
        · have hQn : (n : ℤ) ≤ Q * (n : ℤ) := by
            have h := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ Q by omega)
              (show (0 : ℤ) ≤ (n : ℤ) by linarith)
            simpa using h
          simp only [neg_mul, one_mul] at hE6
          linarith [hE6, hQn, h6ylt, hPpos]
      rw [hQ] at hE6
      simp only [neg_mul, one_mul, zero_mul] at hE6
      have h6y : 6 * (y : ℤ) = P := by linarith [hE6]
      by_cases hj0 : j = 0
      · rw [hj0] at hPdef
        simp at hPdef
        rcases hD with rfl | rfl | rfl | rfl <;> norm_num at hPdef h6y <;> omega
      · have key : (2 : ℤ) ^ j * (n : ℤ) = 6 * q * (n : ℤ) := by
          have h6y' : 6 * (y : ℤ) = (2 : ℤ) ^ j * (D : ℤ) := by
            rw [← hPdef]; exact h6y
          linear_combination 6 * hyeq - h6y' - (2 : ℤ) ^ j * h6z
        have hpow_eq : (2 : ℤ) ^ j = 6 * q := by
          apply mul_right_cancel₀ (show (n : ℤ) ≠ 0 by linarith)
          rw [key]
        have h3dvd : (3 : ℤ) ∣ (2 : ℤ) ^ j := ⟨2 * q, by linarith [hpow_eq]⟩
        have h32 := Int.Prime.dvd_pow (p := 3) (n := (2 : ℤ)) (k := j)
          (by norm_num) h3dvd
        norm_num at h32
  · -- large exponent: i = m - j < 6
    set i : ℕ := m - j with hidef
    have hi : i < 6 := by omega
    have hji : j + i = m := by omega
    have hpow_ji : (2 : ℤ) ^ j * (2 : ℤ) ^ i = (2 : ℤ) ^ m := by
      rw [← pow_add, hji]
    have h2m : (2 : ℤ) ^ m = (n : ℤ) - 1 := by
      rw [hndef]
      push_cast
      ring
    set Q : ℤ := eps * (x : ℤ) + q * (2 : ℤ) ^ i with hQdef
    have hElarge : (2 : ℤ) ^ i * (y : ℤ) + eps * (x : ℤ) = Q * (n : ℤ) := by
      rw [hQdef]
      linear_combination (2 : ℤ) ^ i * hyeq + eps * (x : ℤ) * hpow_ji +
        eps * (x : ℤ) * h2m
    set a : ℤ := 6 * Q - eps with hadef
    have hEa : 6 * (2 : ℤ) ^ i * (y : ℤ) = a * (n : ℤ) + eps * (D : ℤ) := by
      rw [hadef]
      linear_combination 6 * hElarge - eps * h6z
    have hpowi_pos : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
    have hpowi_ge : (1 : ℤ) ≤ (2 : ℤ) ^ i := one_le_pow₀ (by norm_num)
    have hylt6 : 6 * (2 : ℤ) ^ i * (y : ℤ) < (2 : ℤ) ^ i * ((n : ℤ) - (D : ℤ)) := by
      have h := mul_lt_mul_of_pos_left hyltz
        (show (0 : ℤ) < 6 * (2 : ℤ) ^ i by positivity)
      have h6x : 6 * (x : ℤ) = (n : ℤ) - (D : ℤ) := by linarith [h6z]
      calc 6 * (2 : ℤ) ^ i * (y : ℤ) = (6 * (2 : ℤ) ^ i) * (y : ℤ) := by ring
        _ < (6 * (2 : ℤ) ^ i) * (x : ℤ) := h
        _ = (2 : ℤ) ^ i * ((n : ℤ) - (D : ℤ)) := by
            rw [← h6x]; ring
    have ha_nonneg : 0 ≤ a := by
      by_contra hneg
      push_neg at hneg
      have han : a * (n : ℤ) ≤ -(n : ℤ) := by
        have h := mul_le_mul_of_nonneg_right (show a ≤ -1 by omega)
          (show (0 : ℤ) ≤ (n : ℤ) by linarith)
        linarith [h]
      have hepsD : eps * (D : ℤ) ≤ 63 := by
        rcases heps with rfl | rfl
        · simp only [one_mul]; exact hDzle
        · simp only [neg_mul, one_mul]; linarith [hDz.1]
      have hge : (0 : ℤ) ≤ 6 * (2 : ℤ) ^ i * (y : ℤ) := by positivity
      linarith [hEa, han, hepsD, hge, hnz]
    have ha_lt : a < (2 : ℤ) ^ i := by
      by_contra hge
      push_neg at hge
      have h1 : (0 : ℤ) ≤ (a - (2 : ℤ) ^ i) * (n : ℤ) :=
        mul_nonneg (by linarith) (by linarith)
      have h2 : (0 : ℤ) ≤ (eps + (2 : ℤ) ^ i) * (D : ℤ) := by
        apply mul_nonneg _ hDz.1.le
        rcases heps with rfl | rfl <;> linarith [hpowi_ge]
      have h3 : (a - (2 : ℤ) ^ i) * (n : ℤ) <
          -((eps + (2 : ℤ) ^ i) * (D : ℤ)) := by
        have h := hylt6
        rw [hEa] at h
        have hexpand : (a - (2 : ℤ) ^ i) * (n : ℤ) =
            a * (n : ℤ) - (2 : ℤ) ^ i * (n : ℤ) := by ring
        have hexpand2 : (eps + (2 : ℤ) ^ i) * (D : ℤ) =
            eps * (D : ℤ) + (2 : ℤ) ^ i * (D : ℤ) := by ring
        rw [hexpand, hexpand2]
        linarith [h]
      linarith [h1, h2, h3]
    obtain ⟨w, hw⟩ : ∃ w : ℤ, a + eps * (D : ℤ) = (2 : ℤ) ^ (i + 1) * w := by
      have hdvd1 : (2 : ℤ) ^ (i + 1) ∣ 6 * (2 : ℤ) ^ i * (y : ℤ) :=
        ⟨3 * (y : ℤ), by rw [pow_succ]; ring⟩
      have hdvd2 : (2 : ℤ) ^ (i + 1) ∣ a * ((n : ℤ) - 1) := by
        refine ⟨a * (2 : ℤ) ^ (m - (i + 1)), ?_⟩
        have hsplit : (2 : ℤ) ^ m = (2 : ℤ) ^ (i + 1) * (2 : ℤ) ^ (m - (i + 1)) := by
          rw [← pow_add, show i + 1 + (m - (i + 1)) = m by omega]
        rw [← h2m, hsplit]
        ring
      have hdvd : (2 : ℤ) ^ (i + 1) ∣ a + eps * (D : ℤ) := by
        have heq : a + eps * (D : ℤ) =
            6 * (2 : ℤ) ^ i * (y : ℤ) - a * ((n : ℤ) - 1) := by
          rw [hEa]; ring
        rw [heq]
        exact dvd_sub hdvd1 hdvd2
      obtain ⟨w, hw⟩ := hdvd
      exact ⟨w, hw⟩
    interval_cases i <;>
      rcases hD with rfl | rfl | rfl | rfl <;>
      rcases heps with rfl | rfl <;>
      norm_num at ha_lt hw <;>
      omega

theorem auxFourPow : ∀ t : ℕ, ∃ a : ℕ, 4 ^ t = 3 * a + 1 := by
  intro t
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨4 * a + 1, by rw [pow_succ, ha]; ring⟩

theorem prove_claim_7 : claim_7 := by
  intro t ht
  obtain ⟨a, ha4⟩ := auxFourPow t
  have ha341 : 341 ≤ a := by
    have h : (4 : ℕ) ^ 5 ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    omega
  have hpow : (2 : ℕ) ^ (2 * t + 1) = 6 * a + 2 := by
    have h : (2 : ℕ) ^ (2 * t + 1) = 2 * 4 ^ t := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    omega
  have hn_eq : (2 : ℕ) ^ (2 * t + 1) + 1 = 6 * a + 3 := by omega
  have hd1 : s3_d1 t = 2 * a + 1 := by
    unfold s3_d1
    rw [hn_eq]
    omega
  have hd2 : s3_d2 t = a := by
    unfold s3_d2
    rw [hn_eq]
    omega
  have hd3 : s3_d3 t = a - 2 := by unfold s3_d3; rw [hd2]
  have hd4 : s3_d4 t = a - 8 := by unfold s3_d4; rw [hd2]
  have hd5 : s3_d5 t = a - 10 := by unfold s3_d5; rw [hd2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hd1]
    apply auxLeaderThird (m := 2 * t + 1) (by omega) (by omega)
    · omega
    · omega
  · rw [hd2]
    apply auxLeaderS3 ht (by omega) (Or.inl rfl)
    omega
  · rw [hd3]
    apply auxLeaderS3 ht (by omega) (Or.inr (Or.inl rfl))
    omega
  · rw [hd4]
    apply auxLeaderS3 ht (by omega) (Or.inr (Or.inr (Or.inl rfl)))
    omega
  · rw [hd5]
    apply auxLeaderS3 ht (by omega) (Or.inr (Or.inr (Or.inr rfl)))
    omega

end Sub.S9441
