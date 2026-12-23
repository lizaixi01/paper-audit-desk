import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9505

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
  obtain ⟨j, hjle, hjsign⟩ := auxSignedS3 (m := m) (x := x) (y := y) (k := k) hm hy_eq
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
  obtain ⟨j, hjle, hjsign⟩ := auxSignedS3 (m := m) (x := x) (y := y) (k := k)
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


theorem auxCosetMem {n x k : ℕ} (hk : k < n) :
    (x * 2 ^ k) % n ∈ cycCoset 2 n x := by
  unfold cycCoset
  rw [Finset.mem_image]
  exact ⟨k, Finset.mem_range.mpr hk, rfl⟩

theorem auxEvenNotLeader {m x : ℕ} (hm : 3 ≤ m) (hxpos : 0 < x)
    (hxlt : x < 2 ^ m + 1) (hxeven : Even x) :
    ¬ isCosetLeader 2 (2 ^ m + 1) x := by
  intro hL
  obtain ⟨-, hmin⟩ := hL
  set n : ℕ := 2 ^ m + 1 with hndef
  set z : ℕ := (x * 2 ^ (2 * m - 1)) % n with hzdef
  have hklt : 2 * m - 1 < n := by
    have h := auxTwoMulLtPow m hm
    omega
  have hxz : x ≤ z := hmin z (auxCosetMem hklt)
  have hzlt : z < n := Nat.mod_lt _ (by positivity)
  have hmod : (2 * z) % n = x := by
    have h1 : (x * 2 ^ (2 * m)) % n = x := by
      have hcast : (((x * 2 ^ (2 * m)) % n : ℕ) : ZMod n) = (x : ZMod n) := by
        have h2m : (2 : ZMod n) ^ m = -1 := by
          have h : ((2 ^ m + 1 : ℕ) : ZMod n) = 0 := by
            rw [← hndef]
            simp
          push_cast at h
          linear_combination h
        have h2 : (2 : ZMod n) ^ (2 * m) = 1 := by
          rw [show 2 * m = m * 2 by ring, pow_mul, h2m]
          norm_num
        simp [h2]
      have hmodeq : (x * 2 ^ (2 * m)) % n ≡ x [MOD n] :=
        (ZMod.natCast_eq_natCast_iff _ _ n).mp hcast
      exact Nat.ModEq.eq_of_lt_of_lt hmodeq (Nat.mod_lt _ (by positivity)) hxlt
    have hnext := auxOrbitNext (n := n) (x := x) (j := 2 * m - 1) (by
      have h : (2 : ℕ) ^ 3 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega)
    rw [show 2 * m - 1 + 1 = 2 * m by omega] at hnext
    rw [hnext] at h1
    exact h1
  obtain ⟨q, hq⟩ : ∃ q, 2 * z = n * q + x := by
    refine ⟨(2 * z) / n, ?_⟩
    have h := Nat.mod_add_div (2 * z) n
    omega
  have hqle : q ≤ 1 := by
    by_contra h
    push_neg at h
    have hle : 2 * n ≤ n * q := by
      calc 2 * n = n * 2 := by ring
        _ ≤ n * q := Nat.mul_le_mul_left n h
    omega
  obtain ⟨r, hr⟩ := hxeven
  obtain ⟨u, hu⟩ : ∃ u, n = 2 * u + 1 := by
    refine ⟨2 ^ (m - 1), ?_⟩
    have h : 2 ^ m = 2 * 2 ^ (m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 0 < m)]
    omega
  interval_cases q <;> omega

theorem auxNotLeaderExplicit {t x k z : ℕ}
    (hk : k < 2 ^ (2 * t + 1) + 1)
    (hz : (x * 2 ^ k) % (2 ^ (2 * t + 1) + 1) = z) (hzlt : z < x) :
    ¬ isCosetLeader 2 (2 ^ (2 * t + 1) + 1) x := by
  intro hL
  have hxz : x ≤ z := by
    have h := hL.2 _ (auxCosetMem hk)
    rwa [hz] at h
  omega

theorem auxS3Param16 {t a : ℕ} (ht : 5 ≤ t) (ha4 : 4 ^ t = 3 * a + 1)
    (ha341 : 341 ≤ a) : ∃ s, a = 16 * s + 5 ∧ 21 ≤ s := by
  have hdvd : (16 : ℕ) ∣ 4 ^ t := by
    refine ⟨4 ^ (t - 2), ?_⟩
    have e : (16 : ℕ) * 4 ^ (t - 2) = 4 ^ (2 + (t - 2)) := by
      rw [show (16 : ℕ) = 4 ^ 2 by norm_num, ← pow_add]
    rw [e, show 2 + (t - 2) = t by omega]
  obtain ⟨u, hu⟩ := hdvd
  have hmod : a % 16 = 5 := by omega
  exact ⟨a / 16, by omega, by omega⟩

theorem auxNotLeaderA4 {t a : ℕ} (ht : 5 ≤ t) (ha4 : 4 ^ t = 3 * a + 1)
    (ha341 : 341 ≤ a) :
    ¬ isCosetLeader 2 (2 ^ (2 * t + 1) + 1) (a - 4) := by
  obtain ⟨s, hs, hs21⟩ := auxS3Param16 ht ha4 ha341
  have hpow : (2 : ℕ) ^ (2 * t + 1) = 6 * a + 2 := by
    have h : (2 : ℕ) ^ (2 * t + 1) = 2 * 4 ^ t := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    omega
  apply auxNotLeaderExplicit (k := 2 * t - 3) (z := 5 * s + 2)
  · have h := auxTwoMulLtPow (2 * t + 1) (by omega)
    omega
  · have hmult : (2 : ℕ) ^ (2 * t - 3) = 6 * s + 2 := by
      have e : 8 * 2 ^ (2 * t - 3) = 4 ^ t := by
        have e1 : (8 : ℕ) * 2 ^ (2 * t - 3) = 2 ^ (3 + (2 * t - 3)) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
        rw [e1, show 3 + (2 * t - 3) = 2 * t by omega, pow_mul]
        norm_num
      omega
    rw [hmult, show (2 : ℕ) ^ (2 * t + 1) + 1 = 96 * s + 33 by omega,
      show a - 4 = 16 * s + 1 by omega]
    have hprod : (16 * s + 1) * (6 * s + 2) = (96 * s + 33) * s + (5 * s + 2) := by
      ring
    rw [hprod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · omega

theorem auxNotLeaderA6 {t a : ℕ} (ht : 5 ≤ t) (ha4 : 4 ^ t = 3 * a + 1)
    (ha341 : 341 ≤ a) :
    ¬ isCosetLeader 2 (2 ^ (2 * t + 1) + 1) (a - 6) := by
  obtain ⟨s, hs, hs21⟩ := auxS3Param16 ht ha4 ha341
  obtain ⟨u, hu⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  have hpow : (2 : ℕ) ^ (2 * t + 1) = 6 * a + 2 := by
    have h : (2 : ℕ) ^ (2 * t + 1) = 2 * 4 ^ t := by
      rw [pow_succ, pow_mul]
      norm_num
      ring
    omega
  apply auxNotLeaderExplicit (k := 4 * t - 2) (z := 7 * u + 9)
  · have h := auxTwoMulLtPow (2 * t + 1) (by omega)
    omega
  · have hmult : (2 : ℕ) ^ (4 * t - 2) = 64 * (3 * u + 4) ^ 2 := by
      have e : 4 * 2 ^ (4 * t - 2) = (4 ^ t) ^ 2 := by
        have e1 : (4 : ℕ) * 2 ^ (4 * t - 2) = 2 ^ (2 + (4 * t - 2)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
        rw [e1, show 2 + (4 * t - 2) = 4 * t by omega]
        rw [show (4 : ℕ) ^ t = 2 ^ (2 * t) by rw [pow_mul]; norm_num, ← pow_mul]
        congr 1
        ring
      have e2 : (4 ^ t) ^ 2 = 256 * (3 * u + 4) ^ 2 := by
        rw [ha4]
        have h1 : 3 * a + 1 = 16 * (3 * u + 4) := by omega
        rw [h1]
        ring
      omega
    rw [hmult, show (2 : ℕ) ^ (2 * t + 1) + 1 = 96 * u + 129 by omega,
      show a - 6 = 16 * u + 15 by omega]
    have hprod : (16 * u + 15) * (64 * (3 * u + 4) ^ 2) =
        (96 * u + 129) * (96 * u ^ 2 + 217 * u + 119) + (7 * u + 9) := by
      ring
    rw [hprod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · omega

theorem prove_claim_10 : claim_10 := by
  intro t ht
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
  obtain ⟨s, hs, hs21⟩ := auxS3Param16 ht ha4 ha341
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · rw [hd4, hd5]; omega
  · rw [hd3, hd4]; omega
  · rw [hd2, hd3]; omega
  · rw [hd1, hd2]; omega
  · intro x hxL
    by_cases hxle : x ≤ s3_d5 t
    · exact Or.inl hxle
    · push_neg at hxle
      have hxpos : 0 < x := by rw [hd5] at hxle; omega
      have hxlt : x < 2 ^ (2 * t + 1) + 1 := hxL.1
      have hxodd : Odd x := by
        by_contra h
        rw [Nat.not_odd_iff_even] at h
        exact auxEvenNotLeader (m := 2 * t + 1) (by omega) hxpos hxlt h hxL
      by_cases hxgt : s3_d2 t < x
      · by_cases hxd1 : x = s3_d1 t
        · exact Or.inr (Or.inr (Or.inr (Or.inr hxd1)))
        · exact absurd hxL (auxS3Core ht hxodd hxgt hxd1)
      · push_neg at hxgt
        have haodd : Odd a := ⟨8 * s + 2, by omega⟩
        obtain ⟨r, hr⟩ := hxodd
        obtain ⟨u, hu⟩ := haodd
        rw [hd2] at hxgt
        rw [hd5] at hxle
        have hxcase : x = a - 8 ∨ x = a - 6 ∨ x = a - 4 ∨ x = a - 2 ∨ x = a := by
          omega
        rcases hxcase with rfl | rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (by rw [hd4]))
        · exact absurd hxL (auxNotLeaderA6 ht ha4 ha341)
        · exact absurd hxL (auxNotLeaderA4 ht ha4 ha341)
        · exact Or.inr (Or.inr (Or.inl (by rw [hd3])))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [hd2]))))

end Sub.S9505
