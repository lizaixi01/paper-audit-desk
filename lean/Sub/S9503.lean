import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9503

open Audit.A3722 Finset

theorem auxFourPowS3 : ∀ t : ℕ, ∃ a : ℕ, 4 ^ t = 3 * a + 1 := by
  intro t
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨a, ha⟩ := ih
    exact ⟨4 * a + 1, by rw [pow_succ, ha]; ring⟩

theorem auxTwoMulLtPow : ∀ m : ℕ, 3 ≤ m → 2 * m < 2 ^ m + 1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    omega

theorem auxFlipParity (f : ℕ → ℕ) (hf : ∀ j, f j ≤ 1) :
    ∀ m : ℕ, (∑ j ∈ Finset.range m, if f (j + 1) = f j then 0 else 1) % 2 =
      (f m + f 0) % 2 := by
  intro m
  induction m with
  | zero => simp; have h0 := hf 0; omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := hf m
    have h2 := hf (m + 1)
    have h0 := hf 0
    by_cases h : f (m + 1) = f m <;> simp [h] <;> omega

theorem auxSignedS3 {m x y k : ℕ} (hm : 0 < m) (hy : y = (x * 2 ^ k) % (2 ^ m + 1)) :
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
    ⟨k / (2 * m), k % (2 * m), by
      rw [mul_comm (k / (2 * m)) (2 * m)]
      exact (Nat.div_add_mod k (2 * m)).symm, Nat.mod_lt _ (by omega)⟩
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
  · obtain ⟨j, hj, hjm⟩ : ∃ j, r = m + j ∧ j < m := ⟨r - m, by omega, by omega⟩
    refine ⟨j, hjm.le, Or.inr ?_⟩
    refine hxr.trans ?_
    rw [hj, pow_add]
    have h := Int.ModEq.mul htwo (Int.ModEq.refl ((2 : ℤ) ^ j))
    calc (x : ℤ) * ((2 : ℤ) ^ m * (2 : ℤ) ^ j)
        ≡ (x : ℤ) * ((-1) * (2 : ℤ) ^ j) [ZMOD n] :=
          Int.ModEq.mul (Int.ModEq.refl _) h
      _ = -((x : ℤ) * (2 : ℤ) ^ j) := by ring

theorem auxOrbitComp {m x j : ℕ} (hypos : 0 < (x * 2 ^ j) % (2 ^ m + 1)) :
    (x * 2 ^ (j + m)) % (2 ^ m + 1) = (2 ^ m + 1) - (x * 2 ^ j) % (2 ^ m + 1) := by
  set n : ℕ := 2 ^ m + 1 with hndef
  have hcast : (((x * 2 ^ (j + m)) % n : ℕ) : ZMod n) =
      ((n - (x * 2 ^ j) % n : ℕ) : ZMod n) := by
    have h2m : (2 : ZMod n) ^ m = -1 := by
      have h : ((2 ^ m + 1 : ℕ) : ZMod n) = 0 := by
        rw [← hndef]
        simp
      push_cast at h
      linear_combination h
    have hyj : (((x * 2 ^ j) % n : ℕ) : ZMod n) = (x : ZMod n) * 2 ^ j := by
      simp
    have hym : (((x * 2 ^ (j + m)) % n : ℕ) : ZMod n) =
        (x : ZMod n) * 2 ^ (j + m) := by
      simp
    rw [hym]
    have e1 : (x : ZMod n) * (2 : ZMod n) ^ (j + m) =
        -((x : ZMod n) * 2 ^ j) := by
      rw [pow_add, h2m]
      ring
    rw [e1, ← hyj]
    have hle : (x * 2 ^ j) % n ≤ n := (Nat.mod_lt _ (by positivity)).le
    rw [Nat.cast_sub hle]
    simp
  have hmodeq : (x * 2 ^ (j + m)) % n ≡ n - (x * 2 ^ j) % n [MOD n] :=
    (ZMod.natCast_eq_natCast_iff _ _ n).mp hcast
  refine Nat.ModEq.eq_of_lt_of_lt hmodeq (Nat.mod_lt _ (by positivity)) ?_
  have hn0 : 0 < n := Nat.succ_pos _
  omega

theorem auxOrbitNext {n x j : ℕ} (hn : 2 < n) :
    (x * 2 ^ (j + 1)) % n = (2 * ((x * 2 ^ j) % n)) % n := by
  rw [pow_succ]
  have e : x * (2 ^ j * 2) = 2 * (x * 2 ^ j) := by ring
  rw [e, Nat.mul_mod, Nat.mod_eq_of_lt hn]

theorem auxBoundsS3 {a x n Y : ℕ} (hn : n = 6 * a + 3) (hx : a < x)
    (h1 : x ≤ Y) (h2 : x ≤ n - Y) : n < 6 * Y ∧ 6 * Y < 5 * n := by
  omega

theorem auxTransS3 (Y Y' N B B' S S' : ℕ) (E E' : ℤ)
    (hN : ∃ a : ℕ, N = 6 * a + 3)
    (hbd : N < 6 * Y ∧ 6 * Y < 5 * N)
    (hbd' : N < 6 * Y' ∧ 6 * Y' < 5 * N)
    (hb : (B = 0 ∧ 2 * Y < N) ∨ (B = 1 ∧ N < 2 * Y))
    (hb' : (B' = 0 ∧ 2 * Y' < N) ∨ (B' = 1 ∧ N < 2 * Y'))
    (hnext : Y' = if B = 0 then 2 * Y else 2 * Y - N)
    (he : E = 3 * (Y : ℤ) - (1 + (B : ℤ)) * (N : ℤ))
    (he' : E' = 3 * (Y' : ℤ) - (1 + (B' : ℤ)) * (N : ℤ))
    (he0 : E ≠ 0) (he1 : E' ≠ 0)
    (hs : S = if 0 < E then 1 else 0)
    (hs' : S' = if 0 < E' then 1 else 0) :
    (if B' = B then 0 else 1) + (if S' = S then 0 else 1) = 1 := by
  obtain ⟨a, rfl⟩ := hN
  rcases hb with ⟨rfl, hlt⟩ | ⟨rfl, hgt⟩ <;>
    rcases hb' with ⟨rfl, hlt'⟩ | ⟨rfl, hgt'⟩ <;>
    norm_num at hnext ⊢ <;>
    by_cases hs0 : 0 < E <;> by_cases hs1 : 0 < E' <;>
    simp [hs, hs', hs0, hs1] <;> omega

theorem auxParityContra (sumB sumS m b0 bm s0 sm : ℕ)
    (hsum : sumB + sumS = m)
    (hparB : sumB % 2 = (bm + b0) % 2)
    (hparS : sumS % 2 = (sm + s0) % 2)
    (hb : bm + b0 = 1) (hs : sm + s0 = 1)
    (hm : ∃ t : ℕ, m = 2 * t + 1) : False := by
  obtain ⟨t, rfl⟩ := hm
  omega

theorem auxEpsNeS3 {m x Y j a : ℕ} (hm : 0 < m) (hn : 2 ^ m + 1 = 6 * a + 3)
    (hxlt : x < 2 ^ m + 1) (hxodd : Odd x) (hxne : x ≠ 2 * a + 1)
    (hY : Y = (x * 2 ^ j) % (2 ^ m + 1))
    (hYeq : Y = 2 * a + 1 ∨ Y = 4 * a + 2) : False := by
  obtain ⟨j', hj'le, hsign⟩ := auxSignedS3 (m := m) (x := x) (y := Y) (k := j) hm hY
  have hnz : ((2 ^ m + 1 : ℕ) : ℤ) = 6 * (a : ℤ) + 3 := by exact_mod_cast hn
  have hdvd_int : ((2 ^ m + 1 : ℕ) : ℤ) ∣ 3 * (x : ℤ) * 2 ^ j' := by
    rcases hsign with hsign | hsign
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hsign
      rcases hYeq with hY1 | hY1
      · refine ⟨3 * q + 1, ?_⟩
        rw [hnz] at hq ⊢
        simp only [hY1] at hq
        push_cast at hq ⊢
        linarith [hq]
      · refine ⟨3 * q + 2, ?_⟩
        rw [hnz] at hq ⊢
        simp only [hY1] at hq
        push_cast at hq ⊢
        linarith [hq]
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hsign
      rcases hYeq with hY1 | hY1
      · refine ⟨-3 * q - 1, ?_⟩
        rw [hnz] at hq ⊢
        simp only [hY1] at hq
        push_cast at hq ⊢
        linarith [hq]
      · refine ⟨-3 * q - 2, ?_⟩
        rw [hnz] at hq ⊢
        simp only [hY1] at hq
        push_cast at hq ⊢
        linarith [hq]
  have hdvd_nat : (2 ^ m + 1) ∣ 3 * x * 2 ^ j' :=
    Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_int)
  have hcop : Nat.Coprime (2 ^ m + 1) (2 ^ j') := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact ⟨3 * a + 1, by omega⟩
  have hnx : (2 ^ m + 1) ∣ 3 * x := hcop.dvd_of_dvd_mul_right hdvd_nat
  obtain ⟨q, hq⟩ := hnx
  have hqle : q ≤ 2 := by
    by_contra h
    push_neg at h
    have hle : 3 * (2 ^ m + 1) ≤ q * (2 ^ m + 1) := Nat.mul_le_mul_right _ h
    rw [hn] at hq hle hxlt
    rw [mul_comm (6 * a + 3) q] at hq
    omega
  obtain ⟨r, hr⟩ := hxodd
  rw [hn] at hq
  interval_cases q <;> omega


theorem auxS3Core {t x : ℕ} (ht : 5 ≤ t) (hxodd : Odd x)
    (hxgt : s3_d2 t < x) (hxne : x ≠ s3_d1 t) :
    ¬ isCosetLeader 2 (2 ^ (2 * t + 1) + 1) x := by
  intro hL
  obtain ⟨a, ha4⟩ := auxFourPowS3 t
  have ha341 : 341 ≤ a := by
    have h : (4 : ℕ) ^ 5 ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    omega
  have hpow : (2 : ℕ) ^ (2 * t + 1) = 6 * a + 2 := by
    have h : (2 : ℕ) ^ (2 * t + 1) = 2 * 4 ^ t := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    omega
  set m : ℕ := 2 * t + 1 with hmdef
  set n : ℕ := 2 ^ m + 1 with hndef
  have hn : n = 6 * a + 3 := by omega
  have hd1 : s3_d1 t = 2 * a + 1 := by
    unfold s3_d1
    have e : (2 : ℕ) ^ (2 * t + 1) + 1 = 6 * a + 3 := by omega
    rw [e]
    omega
  have hd2 : s3_d2 t = a := by
    unfold s3_d2
    have e : (2 : ℕ) ^ (2 * t + 1) + 1 = 6 * a + 3 := by omega
    rw [e]
    omega
  have hxpos : 0 < x := by omega
  have hxlt : x < n := hL.1
  have h2mn : 2 * m < n := by
    have h := auxTwoMulLtPow m (by omega)
    omega
  set y : ℕ → ℕ := fun j => (x * 2 ^ j) % n with hydef
  have hy_mem : ∀ j : ℕ, j ≤ 2 * m → y j ∈ cycCoset 2 n x := by
    intro j hj
    unfold cycCoset
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
  have hy_le : ∀ j : ℕ, j ≤ 2 * m → x ≤ y j := fun j hj => hL.2 _ (hy_mem j hj)
  have hy_lt : ∀ j : ℕ, y j < n := fun j => Nat.mod_lt _ (by omega)
  have hy_pos : ∀ j : ℕ, j ≤ 2 * m → 0 < y j := fun j hj => by
    have h := hy_le j hj
    omega
  have hy_comp : ∀ j : ℕ, j ≤ m → y (j + m) = n - y j := by
    intro j hj
    exact auxOrbitComp (hy_pos j (by omega))
  have hy_bounds : ∀ j : ℕ, j ≤ m → n < 6 * y j ∧ 6 * y j < 5 * n := by
    intro j hj
    have h1 := hy_le j (by omega)
    have h2 := hy_le (j + m) (by omega)
    rw [hy_comp j hj] at h2
    exact auxBoundsS3 hn (by omega) h1 h2
  set b : ℕ → ℕ := fun j => if 2 * y j < n then 0 else 1 with hbdef
  set eps : ℕ → ℤ := fun j => 3 * (y j : ℤ) - (1 + (b j : ℤ)) * (n : ℤ) with hepsdef
  set sgn : ℕ → ℕ := fun j => if 0 < eps j then 1 else 0 with hsgndef
  have hb_le : ∀ j, b j ≤ 1 := by
    intro j
    unfold b
    split <;> omega
  have hsgn_le : ∀ j, sgn j ≤ 1 := by
    intro j
    unfold sgn
    split <;> omega
  have hb_spec : ∀ j, (b j = 0 ∧ 2 * y j < n) ∨ (b j = 1 ∧ n < 2 * y j) := by
    intro j
    by_cases h : 2 * y j < n
    · exact Or.inl ⟨by simp [hbdef, h], h⟩
    · have hne : 2 * y j ≠ n := by omega
      exact Or.inr ⟨by simp [hbdef, h], by omega⟩
  have heps_ne : ∀ j : ℕ, j ≤ m → eps j ≠ 0 := by
    intro j hj he0
    have hyj_eq : y j = 2 * a + 1 ∨ y j = 4 * a + 2 := by
      rcases hb_spec j with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
        simp only [hepsdef, hb, hn] at he0 <;> omega
    exact auxEpsNeS3 (by omega) (by omega) hxlt hxodd (by omega) rfl hyj_eq
  have hy_next : ∀ j : ℕ, y (j + 1) = if b j = 0 then 2 * y j else 2 * y j - n := by
    intro j
    have hmod : y (j + 1) = (2 * y j) % n := auxOrbitNext (by omega)
    rcases hb_spec j with ⟨hb, hlt⟩ | ⟨hb, hgt⟩
    · simp [hb, hmod, Nat.mod_eq_of_lt hlt]
    · have hlt2 : 2 * y j - n < n := by
        have h := hy_lt j
        omega
      have e : (2 * y j) % n = 2 * y j - n := by
        conv_lhs => rw [show 2 * y j = (2 * y j - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      simp [hb, hmod, e]
  have htrans : ∀ j : ℕ, j < m →
      (if b (j + 1) = b j then 0 else 1) +
        (if sgn (j + 1) = sgn j then 0 else 1) = 1 := by
    intro j hj
    exact auxTransS3 (y j) (y (j + 1)) n (b j) (b (j + 1)) (sgn j) (sgn (j + 1))
      (eps j) (eps (j + 1)) ⟨a, hn⟩ (hy_bounds j hj.le) (hy_bounds (j + 1) hj)
      (hb_spec j) (hb_spec (j + 1)) (hy_next j) rfl rfl
      (heps_ne j hj.le) (heps_ne (j + 1) hj) rfl rfl
  have hsum : (∑ j ∈ Finset.range m, if b (j + 1) = b j then 0 else 1) +
      (∑ j ∈ Finset.range m, if sgn (j + 1) = sgn j then 0 else 1) = m := by
    rw [← Finset.sum_add_distrib]
    have h : ∀ j ∈ Finset.range m,
        (if b (j + 1) = b j then 0 else 1) +
          (if sgn (j + 1) = sgn j then 0 else 1) = 1 := by
      intro j hj
      exact htrans j (Finset.mem_range.mp hj)
    rw [Finset.sum_congr rfl h]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hy0 : y 0 = x := by
    simp [hydef, Nat.mod_eq_of_lt hxlt]
  have hym : y m = n - x := by
    have h := hy_comp 0 (by omega)
    rw [hy0] at h
    simpa using h
  have hb_end : b m ≠ b 0 := by
    rcases hb_spec m with ⟨hbm, h1⟩ | ⟨hbm, h1⟩ <;>
      rcases hb_spec 0 with ⟨hb0, h0⟩ | ⟨hb0, h0⟩ <;>
      rw [hym] at h1 <;> rw [hy0] at h0 <;> omega
  have heps_end : eps m = -eps 0 := by
    have hb0le := hb_le 0
    have hbmle := hb_le m
    have hbsum : b m + b 0 = 1 := by omega
    have hbsumz : (b m : ℤ) + (b 0 : ℤ) = 1 := by exact_mod_cast hbsum
    simp only [hepsdef, hym, hy0]
    push_cast [Nat.cast_sub hxlt.le]
    linear_combination -(n : ℤ) * hbsumz
  have hsgn_end : sgn m ≠ sgn 0 := by
    have he0 := heps_ne 0 (by omega)
    by_cases hs : 0 < eps 0 <;> simp [hsgndef, heps_end, hs] <;> omega
  have hpar_b := auxFlipParity b hb_le m
  have hpar_s := auxFlipParity sgn hsgn_le m
  have hb0le := hb_le 0
  have hbmle := hb_le m
  have hs0le := hsgn_le 0
  have hsmle := hsgn_le m
  have hbsum : b m + b 0 = 1 := by omega
  have hssum : sgn m + sgn 0 = 1 := by omega
  exact auxParityContra _ _ m (b 0) (b m) (sgn 0) (sgn m)
    hsum hpar_b hpar_s hbsum hssum ⟨t, hmdef⟩

theorem prove_claim_8 : claim_8 := by
  intro t x ht hxodd hge hle
  obtain ⟨a, ha4⟩ := auxFourPowS3 t
  have ha341 : 341 ≤ a := by
    have h : (4 : ℕ) ^ 5 ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    omega
  have hd1 : s3_d1 t = 2 * a + 1 := by
    unfold s3_d1
    have e : (2 : ℕ) ^ (2 * t + 1) + 1 = 6 * a + 3 := by
      have h : (2 : ℕ) ^ (2 * t + 1) = 2 * 4 ^ t := by
        rw [pow_succ, pow_mul]
        norm_num
        ring
      omega
    rw [e]
    omega
  have hd2 : s3_d2 t = a := by
    unfold s3_d2
    have e : (2 : ℕ) ^ (2 * t + 1) + 1 = 6 * a + 3 := by
      have h : (2 : ℕ) ^ (2 * t + 1) = 2 * 4 ^ t := by
        rw [pow_succ, pow_mul]
        norm_num
        ring
      omega
    rw [e]
    omega
  have h16 : 16 * 2 ^ (2 * t - 4) = 4 ^ t := by
    have e1 : (16 : ℕ) * 2 ^ (2 * t - 4) = 2 ^ (2 * t) := by
      rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
      congr 1
      omega
    rw [e1, pow_mul]
    norm_num
  exact auxS3Core ht hxodd (by omega) (by omega)

end Sub.S9503
