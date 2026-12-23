import Mathlib
import Audit.A3722

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9506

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

theorem auxSignedS4 {m x y k : ℕ} (hm : 0 < m) (hy : y = (x * 2 ^ k) % (2 ^ m + 1)) :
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

theorem auxTransS4 (Y Y' N K K' W W' : ℕ) (E E' : ℤ)
    (hN : ∃ c : ℕ, N = 40 * c + 25)
    (hbd : 7 * N < 40 * Y ∧ 40 * Y < 33 * N)
    (hbd' : 7 * N < 40 * Y' ∧ 40 * Y' < 33 * N)
    (hk : (K = 1 ∧ 10 * Y < 3 * N) ∨ (K = 2 ∧ 3 * N < 10 * Y ∧ 2 * Y < N) ∨
      (K = 3 ∧ N < 2 * Y ∧ 10 * Y < 7 * N) ∨ (K = 4 ∧ 7 * N < 10 * Y))
    (hk' : (K' = 1 ∧ 10 * Y' < 3 * N) ∨ (K' = 2 ∧ 3 * N < 10 * Y' ∧ 2 * Y' < N) ∨
      (K' = 3 ∧ N < 2 * Y' ∧ 10 * Y' < 7 * N) ∨ (K' = 4 ∧ 7 * N < 10 * Y'))
    (hnext : Y' = if 2 * Y < N then 2 * Y else 2 * Y - N)
    (he : E = 5 * (Y : ℤ) - (K : ℤ) * (N : ℤ))
    (he' : E' = 5 * (Y' : ℤ) - (K' : ℤ) * (N : ℤ))
    (he0 : E ≠ 0) (he1 : E' ≠ 0)
    (hw : W = if K = 1 then (if 0 < E then 2 else 0)
      else if K = 2 then (if 0 < E then 3 else 1)
      else if K = 3 then (if 0 < E then 1 else 3)
      else (if 0 < E then 0 else 2))
    (hw' : W' = if K' = 1 then (if 0 < E' then 2 else 0)
      else if K' = 2 then (if 0 < E' then 3 else 1)
      else if K' = 3 then (if 0 < E' then 1 else 3)
      else (if 0 < E' then 0 else 2))
    (hI : (K = 2 → E < 0 → -(N : ℤ) < 4 * E) ∧
      (K = 3 → 0 < E → 4 * E < (N : ℤ))) :
    W' = (W + 1) % 4 ∧
      (K' = 2 → E' < 0 → -(N : ℤ) < 4 * E') ∧
      (K' = 3 → 0 < E' → 4 * E' < (N : ℤ)) := by
  obtain ⟨c, rfl⟩ := hN
  subst hw
  subst hw'
  by_cases hlt : 2 * Y < 40 * c + 25 <;>
    simp only [hlt, if_true, if_false] at hnext <;>
    rcases hk with ⟨rfl, h1⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩ <;>
    rcases hk' with ⟨rfl, h1'⟩ | ⟨rfl, h1', h2'⟩ | ⟨rfl, h1', h2'⟩ | ⟨rfl, h1'⟩ <;>
    by_cases hs0 : 0 < E <;> by_cases hs1 : 0 < E' <;>
    simp only [hs0, hs1, if_true, if_false, reduceCtorEq] at hI ⊢ <;>
    norm_num at hI ⊢ <;>
    omega


theorem auxSixteenPow : ∀ u : ℕ, ∃ d : ℕ, 16 ^ u = 15 * d + 1 := by
  intro u
  induction u with
  | zero => exact ⟨0, rfl⟩
  | succ u ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨16 * d + 1, by rw [pow_succ, hd]; ring⟩

theorem auxBoundsS4 {c x n Y : ℕ} (hn : n = 40 * c + 25) (hx : 7 * c + 4 < x)
    (h1 : x ≤ Y) (h2 : x ≤ n - Y) : 7 * n < 40 * Y ∧ 40 * Y < 33 * n := by
  omega

theorem auxEpsNeS4 {m x Y j c K : ℕ} (hm : 0 < m) (hn : 2 ^ m + 1 = 40 * c + 25)
    (hxlt : x < 2 ^ m + 1) (hxgt : 7 * c + 4 < x) (hxlt1 : x < 8 * c + 5)
    (hY : Y = (x * 2 ^ j) % (2 ^ m + 1)) (hK : K ≤ 4)
    (heq : 5 * Y = K * (2 ^ m + 1)) : False := by
  obtain ⟨j', hj'le, hsign⟩ := auxSignedS4 (m := m) (x := x) (y := Y) (k := j) hm hY
  have hnz : ((2 ^ m + 1 : ℕ) : ℤ) = 40 * (c : ℤ) + 25 := by exact_mod_cast hn
  have hdvd_int : ((2 ^ m + 1 : ℕ) : ℤ) ∣ 5 * (x : ℤ) * 2 ^ j' := by
    rcases hsign with hsign | hsign
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hsign
      refine ⟨5 * q + (K : ℤ), ?_⟩
      have heqz : 5 * (Y : ℤ) = (K : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) := by
        exact_mod_cast heq
      rw [hnz] at hq heqz ⊢
      push_cast at hq heqz ⊢
      linear_combination 5 * hq + heqz
    · obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hsign
      refine ⟨-5 * q - (K : ℤ), ?_⟩
      have heqz : 5 * (Y : ℤ) = (K : ℤ) * ((2 ^ m + 1 : ℕ) : ℤ) := by
        exact_mod_cast heq
      rw [hnz] at hq heqz ⊢
      push_cast at hq heqz ⊢
      linear_combination -5 * hq - heqz
  have hdvd_nat : (2 ^ m + 1) ∣ 5 * x * 2 ^ j' :=
    Int.natCast_dvd_natCast.mp (by exact_mod_cast hdvd_int)
  have hcop : Nat.Coprime (2 ^ m + 1) (2 ^ j') := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact ⟨20 * c + 12, by omega⟩
  have hnx : (2 ^ m + 1) ∣ 5 * x := hcop.dvd_of_dvd_mul_right hdvd_nat
  obtain ⟨q, hq⟩ := hnx
  have hqle : q ≤ 4 := by
    by_contra h
    push_neg at h
    have hle : 5 * (2 ^ m + 1) ≤ q * (2 ^ m + 1) := Nat.mul_le_mul_right _ h
    rw [hn] at hq hle hxlt
    rw [mul_comm (40 * c + 25) q] at hq
    omega
  rw [hn] at hq
  interval_cases q <;> omega

theorem auxS4Param {t : ℕ} (ht : 2 ≤ t) :
    ∃ c : ℕ, 25 ≤ c ∧ 2 ^ (4 * t - 1) = 5 * c + 3 ∧
      2 ^ (4 * t + 2) + 1 = 40 * c + 25 ∧
      s4_d1 t = 8 * c + 5 ∧ s4_d2 t = 7 * c + 4 := by
  obtain ⟨u, hu⟩ : ∃ u, t = u + 2 := ⟨t - 2, by omega⟩
  obtain ⟨d, hd⟩ := auxSixteenPow u
  refine ⟨384 * d + 25, by omega, ?_, ?_, ?_, ?_⟩
  · have e : (2 : ℕ) ^ (4 * t - 1) = 128 * 16 ^ u := by
      rw [hu]
      have e1 : 4 * (u + 2) - 1 = 4 * u + 7 := by omega
      rw [e1, pow_add]
      have e2 : (2 : ℕ) ^ (4 * u) = 16 ^ u := by
        rw [pow_mul]
        norm_num
      rw [e2]
      norm_num
      ring
    omega
  · have e : (2 : ℕ) ^ (4 * t + 2) = 8 * 2 ^ (4 * t - 1) := by
      rw [show 4 * t + 2 = (4 * t - 1) + 3 by omega, pow_add]
      norm_num
      ring
    have e2 : (2 : ℕ) ^ (4 * t - 1) = 5 * (384 * d + 25) + 3 := by
      have e3 : (2 : ℕ) ^ (4 * t - 1) = 128 * 16 ^ u := by
        rw [hu]
        have e1 : 4 * (u + 2) - 1 = 4 * u + 7 := by omega
        rw [e1, pow_add]
        have e4 : (2 : ℕ) ^ (4 * u) = 16 ^ u := by
          rw [pow_mul]
          norm_num
        rw [e4]
        norm_num
        ring
      omega
    omega
  · unfold s4_d1
    have e : (2 : ℕ) ^ (4 * t + 2) + 1 = 40 * (384 * d + 25) + 25 := by
      have e1 : (2 : ℕ) ^ (4 * t + 2) = 8 * 2 ^ (4 * t - 1) := by
        rw [show 4 * t + 2 = (4 * t - 1) + 3 by omega, pow_add]
        norm_num
        ring
      have e2 : (2 : ℕ) ^ (4 * t - 1) = 5 * (384 * d + 25) + 3 := by
        have e3 : (2 : ℕ) ^ (4 * t - 1) = 128 * 16 ^ u := by
          rw [hu]
          have e4 : 4 * (u + 2) - 1 = 4 * u + 7 := by omega
          rw [e4, pow_add]
          have e5 : (2 : ℕ) ^ (4 * u) = 16 ^ u := by
            rw [pow_mul]
            norm_num
          rw [e5]
          norm_num
          ring
        omega
      omega
    rw [e]
    omega
  · unfold s4_d2
    have e1 : (2 : ℕ) ^ (4 * t - 1) = 5 * (384 * d + 25) + 3 := by
      have e3 : (2 : ℕ) ^ (4 * t - 1) = 128 * 16 ^ u := by
        rw [hu]
        have e4 : 4 * (u + 2) - 1 = 4 * u + 7 := by omega
        rw [e4, pow_add]
        have e5 : (2 : ℕ) ^ (4 * u) = 16 ^ u := by
          rw [pow_mul]
          norm_num
        rw [e5]
        norm_num
        ring
      omega
    have e2 : (2 : ℕ) ^ (4 * t) = 10 * (384 * d + 25) + 6 := by
      have e3 : (2 : ℕ) ^ (4 * t) = 2 * 2 ^ (4 * t - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      omega
    rw [e1, e2]
    omega

theorem auxS4Core {t x : ℕ} (ht : 2 ≤ t) (hxodd : Odd x)
    (hxgt : s4_d2 t < x) (hxne : x ≠ s4_d1 t) :
    ¬ isCosetLeader 2 (2 ^ (4 * t + 2) + 1) x := by
  intro hL
  obtain ⟨c, hc25, hA, hn_eq, hd1, hd2⟩ := auxS4Param ht
  set m : ℕ := 4 * t + 2 with hmdef
  set n : ℕ := 2 ^ m + 1 with hndef
  have hn : n = 40 * c + 25 := hn_eq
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
  have hy_pos : ∀ j : ℕ, j ≤ 2 * m → 0 < y j := fun j hj =>
    lt_of_lt_of_le hxpos (hy_le j hj)
  have hy_comp : ∀ j : ℕ, j ≤ m → y (j + m) = n - y j := by
    intro j hj
    exact auxOrbitComp (hy_pos j (by omega))
  have hy_bounds : ∀ j : ℕ, j ≤ m → 7 * n < 40 * y j ∧ 40 * y j < 33 * n := by
    intro j hj
    have h1 := hy_le j (by omega)
    have h2 := hy_le (j + m) (by omega)
    rw [hy_comp j hj] at h2
    exact auxBoundsS4 hn (by omega) h1 h2
  have hxlt1 : x < 8 * c + 5 := by
    by_contra hge
    push_neg at hge
    have hxgt1 : 8 * c + 5 < x := by omega
    have hz : 2 * y (m - 1) = n - x := by
      have hmod : (2 * y (m - 1)) % n = n - x := by
        have e1 : y (m - 1 + 1) = (2 * y (m - 1)) % n := auxOrbitNext (by omega)
        have e2 : m - 1 + 1 = m := by omega
        rw [e2] at e1
        have e3 : y m = n - x := by
          have h := hy_comp 0 (by omega)
          have hy0 : y 0 = x := by
            simp [hydef, Nat.mod_eq_of_lt hxlt]
          rw [hy0] at h
          simpa using h
        rw [e3] at e1
        exact e1.symm
      obtain ⟨q, hq⟩ : ∃ q, 2 * y (m - 1) = n * q + (n - x) :=
        ⟨(2 * y (m - 1)) / n, by
          have h := Nat.div_add_mod (2 * y (m - 1)) n
          rw [hmod] at h
          omega⟩
      have hylt := hy_lt (m - 1)
      obtain ⟨r, hr⟩ := hxodd
      have hqle : q ≤ 1 := by
        by_contra h
        push_neg at h
        have hle : 2 * n ≤ n * q := by
          calc 2 * n = n * 2 := by ring
            _ ≤ n * q := Nat.mul_le_mul_left n h
        omega
      interval_cases q <;> omega
    have h3x : 3 * x ≤ n := by
      have h := hy_le (m - 1) (by omega)
      omega
    have hy2 : y 2 = (4 * x) % n := by
      simp only [hydef]
      norm_num
      ring_nf
    have hle2 := hy_le 2 (by omega)
    have hlecomp := hy_le (2 + m) (by omega)
    rw [hy_comp 2 (by omega)] at hlecomp
    by_cases h4 : 4 * x < n
    · rw [hy2, Nat.mod_eq_of_lt h4] at hle2 hlecomp
      omega
    · have hy2eq : y 2 = 4 * x - n := by
        rw [hy2]
        conv_lhs => rw [show 4 * x = (4 * x - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hy2eq] at hle2 hlecomp
      obtain ⟨a, ha4⟩ := auxFourPowS3 (2 * t + 1)
      have hn3 : n = 3 * a + 2 := by
        have e : (2 : ℕ) ^ m = 4 ^ (2 * t + 1) := by
          rw [hmdef, show 4 * t + 2 = 2 * (2 * t + 1) by omega, pow_mul]
          norm_num
        omega
      omega
  set k : ℕ → ℕ := fun j =>
    if 10 * y j < 3 * n then 1
    else if 2 * y j < n then 2
    else if 10 * y j < 7 * n then 3 else 4 with hkdef
  set eps : ℕ → ℤ := fun j => 5 * (y j : ℤ) - (k j : ℤ) * (n : ℤ) with hepsdef
  set w : ℕ → ℕ := fun j =>
    if k j = 1 then (if 0 < eps j then 2 else 0)
    else if k j = 2 then (if 0 < eps j then 3 else 1)
    else if k j = 3 then (if 0 < eps j then 1 else 3)
    else (if 0 < eps j then 0 else 2) with hwdef
  have hk_spec : ∀ j : ℕ,
      (k j = 1 ∧ 10 * y j < 3 * n) ∨
      (k j = 2 ∧ 3 * n < 10 * y j ∧ 2 * y j < n) ∨
      (k j = 3 ∧ n < 2 * y j ∧ 10 * y j < 7 * n) ∨
      (k j = 4 ∧ 7 * n < 10 * y j) := by
    intro j
    by_cases h1 : 10 * y j < 3 * n
    · exact Or.inl ⟨by simp [hkdef, h1], h1⟩
    · have h1' : 3 * n < 10 * y j := by
        have hne : 10 * y j ≠ 3 * n := by omega
        omega
      by_cases h2 : 2 * y j < n
      · exact Or.inr (Or.inl ⟨by simp [hkdef, h1, h2], h1', h2⟩)
      · have h2' : n < 2 * y j := by
          have hne : 2 * y j ≠ n := by omega
          omega
        by_cases h3 : 10 * y j < 7 * n
        · exact Or.inr (Or.inr (Or.inl ⟨by simp [hkdef, h1, h2, h3], h2', h3⟩))
        · have h3' : 7 * n < 10 * y j := by
            have hne : 10 * y j ≠ 7 * n := by omega
            omega
          exact Or.inr (Or.inr (Or.inr ⟨by simp [hkdef, h1, h2, h3], h3'⟩))
  have hk_le : ∀ j : ℕ, k j ≤ 4 := by
    intro j
    rcases hk_spec j with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, -⟩ | ⟨h, -⟩ <;> omega
  have heps_ne : ∀ j : ℕ, j ≤ m → eps j ≠ 0 := by
    intro j hj he0
    have heq : 5 * y j = k j * n := by
      have h : (5 * y j : ℤ) = (k j : ℤ) * (n : ℤ) := by
        simp only [hepsdef] at he0
        linarith [he0]
      exact_mod_cast h
    exact auxEpsNeS4 (by omega) (by omega) hxlt (by omega) hxlt1 rfl (hk_le j) heq
  have hy_next : ∀ j : ℕ, y (j + 1) = if 2 * y j < n then 2 * y j else 2 * y j - n := by
    intro j
    have hmod : y (j + 1) = (2 * y j) % n := auxOrbitNext (by omega)
    by_cases h : 2 * y j < n
    · simp [h, hmod, Nat.mod_eq_of_lt h]
    · have hgt : n < 2 * y j := by
        have hne : 2 * y j ≠ n := by omega
        omega
      have e : (2 * y j) % n = 2 * y j - n := by
        conv_lhs => rw [show 2 * y j = (2 * y j - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by
          have hlt := hy_lt j
          omega)]
      simp [h, hmod, e]
  have htrans : ∀ j : ℕ, j < m →
      ((k j = 2 → eps j < 0 → -(n : ℤ) < 4 * eps j) ∧
        (k j = 3 → 0 < eps j → 4 * eps j < (n : ℤ))) →
      w (j + 1) = (w j + 1) % 4 ∧
        (k (j + 1) = 2 → eps (j + 1) < 0 → -(n : ℤ) < 4 * eps (j + 1)) ∧
        (k (j + 1) = 3 → 0 < eps (j + 1) → 4 * eps (j + 1) < (n : ℤ)) := by
    intro j hj hI
    exact auxTransS4 (y j) (y (j + 1)) n (k j) (k (j + 1)) (w j) (w (j + 1))
      (eps j) (eps (j + 1)) ⟨c, hn⟩ (hy_bounds j hj.le) (hy_bounds (j + 1) hj)
      (hk_spec j) (hk_spec (j + 1)) (hy_next j) rfl rfl
      (heps_ne j hj.le) (heps_ne (j + 1) hj) rfl rfl hI
  have hy0 : y 0 = x := by
    simp [hydef, Nat.mod_eq_of_lt hxlt]
  have hym : y m = n - x := by
    have h := hy_comp 0 (by omega)
    rw [hy0] at h
    simpa using h
  have hstate : ∀ j : ℕ, j ≤ m → w j = j % 4 ∧
      (k j = 2 → eps j < 0 → -(n : ℤ) < 4 * eps j) ∧
      (k j = 3 → 0 < eps j → 4 * eps j < (n : ℤ)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hk0 : k 0 = 1 := by
        rcases hk_spec 0 with ⟨h, h1⟩ | ⟨h, h1, -⟩ | ⟨h, h1, -⟩ | ⟨h, h1⟩ <;>
          rw [hy0] at h1 <;> omega
      have he0 : eps 0 < 0 := by
        simp only [hepsdef, hy0, hk0]
        push_cast
        omega
      have hw0 : w 0 = 0 := by
        simp only [hwdef, hk0, ite_true]
        rw [if_neg (by omega : ¬ 0 < eps 0)]
      refine ⟨hw0, ?_, ?_⟩ <;> omega
    | succ j ih =>
      intro hj
      have hjm : j < m := hj
      obtain ⟨hwj, hIj⟩ := ih hjm.le
      obtain ⟨hwj1, hIj1⟩ := htrans j hjm hIj
      refine ⟨?_, hIj1⟩
      rw [hwj1, hwj]
      omega
  obtain ⟨hwm, -⟩ := hstate m le_rfl
  have hkm : k m = 4 := by
    have hnx : n - x + x = n := by omega
    have hb_gt : 32 * c + 20 < n - x := by omega
    rcases hk_spec m with ⟨h, h1⟩ | ⟨h, h1, h2⟩ | ⟨h, -, h1⟩ | ⟨h, h1⟩
    · rw [hym] at h1
      omega
    · rw [hym] at h1 h2
      omega
    · rw [hym] at h1
      omega
    · exact h
  have hem : 0 < eps m := by
    simp only [hepsdef, hym, hkm]
    push_cast [Nat.cast_sub hxlt.le]
    omega
  have hwm0 : w m = 0 := by simp [hwdef, hkm, hem]
  omega

theorem auxBound16 {t c : ℕ} (ht : 2 ≤ t)
    (hn_eq : 2 ^ (4 * t + 2) + 1 = 40 * c + 25) :
    3 * 2 ^ (4 * t - 5) < c + 1 := by
  set P : ℕ := 2 ^ (4 * t - 5) with hP
  set Q : ℕ := 2 ^ (4 * t + 2) with hQ
  have e : 128 * P = Q := by
    have e1 : (128 : ℕ) * P = 2 ^ (7 + (4 * t - 5)) := by
      rw [hP, show (128 : ℕ) = 2 ^ 7 by norm_num, ← pow_add]
    have e2 : 7 + (4 * t - 5) = 4 * t + 2 := by omega
    rw [e1, e2]
  omega

theorem prove_claim_16 : claim_16 := by
  intro t x ht hxodd hge hle
  obtain ⟨c, hc25, hA, hn_eq, hd1, hd2⟩ := auxS4Param ht
  have hbound : 3 * 2 ^ (4 * t - 5) < c + 1 := auxBound16 ht hn_eq
  exact auxS4Core ht hxodd (by omega) (by omega)

end Sub.S9506
