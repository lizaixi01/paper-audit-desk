import Mathlib

set_option autoImplicit false

namespace Audit.A2489

def claim_1 : Prop :=
  ∀ (m : ℕ), Odd m → 1 < m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      Function.Bijective (fun x : F =>
        x + x ^ (2 ^ ((m + 1) / 2) - 1) + x ^ (2 ^ m - 2 ^ ((m + 1) / 2) + 1))

def claim_2 : Prop :=
  ∀ (m : ℕ), Odd m → 1 < m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      Function.Bijective (fun x : F =>
        x ^ (2 ^ ((m - 1) / 2) - 1) +
        x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
        x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1))

def claim_3 : Prop :=
  ∀ (m : ℕ), Odd m → 0 < m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      Function.Bijective (fun x : F =>
        x + x ^ 3 + x ^ (2 ^ m + 2 - 2 ^ ((m + 3) / 2)))

def claim_4 : Prop :=
  ∀ (m : ℕ), 0 < m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      ∀ (u v : F), u ≠ 0 →
        ((∃ x : F, x ^ 2 + u * x + v = 0) ↔
          (∑ i ∈ Finset.range m, (v / u ^ 2) ^ (2 ^ i)) = 0)

def claim_5 : Prop :=
  ∀ (m : ℕ), Even m → 2 ≤ m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      Function.Bijective (fun x : F =>
        x + x ^ (2 ^ ((m + 2) / 2) - 1) + x ^ (2 ^ m - 2 ^ (m / 2) + 1))

def claim_6 : Prop :=
  ∀ (k q m : ℕ), 0 < k → IsPrimePow q → ¬ (3 ∣ q) → 0 < m → Even m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q ^ m →
      ((∀ y : F, y ^ (2 * k) + y ^ k * (y ^ (q ^ (m / 2))) ^ k + (y ^ (q ^ (m / 2))) ^ (2 * k) = 0 → y = 0) ↔
        (4 ∣ m ∨ q % 3 = 1 ∨
          (m % 4 = 2 ∧ q % 3 = 2 ∧ (q ^ (m / 2) + 1).factorization 3 ≤ k.factorization 3)))

def claim_7 : Prop :=
  ∀ (k q m : ℕ), 0 < k → IsPrimePow q → ¬ (3 ∣ q) → 0 < m → Even m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = q ^ m →
      (Function.Bijective (fun x : F =>
          x + x ^ (k * q ^ (m / 2) - (k - 1)) +
          x ^ ((k + 1 : ℤ) - (k : ℤ) * (q ^ (m / 2) : ℤ))) ↔
        (4 ∣ m ∨ q % 3 = 1 ∨
          (m % 4 = 2 ∧ q % 3 = 2 ∧ (q ^ (m / 2) + 1).factorization 3 ≤ k.factorization 3)))

def claim_8 : Prop :=
  ∀ (m : ℕ), 0 < m → 4 ∣ m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      Function.Bijective (fun x : F =>
        x + x ^ (2 ^ (m / 2 + 1) - 1) + x ^ (2 ^ m - 2 ^ (m / 2 + 1) + 2))

def claim_9 : Prop :=
  ∀ (m : ℕ), 0 < m → 4 ∣ m →
    ∀ (F : Type) [Field F] [Fintype F], Fintype.card F = 2 ^ m →
      Function.Bijective (fun x : F =>
        x + x ^ (2 ^ (m / 2)) + x ^ (2 ^ m - 2 ^ (m / 2) + 1))

private theorem charP_two_of_card_two_pow {F : Type} [Field F] [Fintype F] {m : ℕ}
    (_hm : 0 < m) (hcard : Fintype.card F = 2 ^ m) : CharP F 2 := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hdvd : ringChar F ∣ 2 ^ m := by
    rw [← hcard, hn]
    exact dvd_pow_self _ (PNat.ne_zero n)
  have h2 : ringChar F ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have heq : ringChar F = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  rw [← heq]
  exact this

private theorem add_self_eq_zero_two {F : Type} [Field F] [CharP F 2] (a : F) : a + a = 0 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc a + a = 2 * a := by ring
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

private theorem eq_of_add_eq_zero_two {F : Type} [Field F] [CharP F 2] {a b : F}
    (h : a + b = 0) : a = b := by
  calc a = a + 0 := (add_zero a).symm
    _ = a + (b + b) := by rw [add_self_eq_zero_two b]
    _ = (a + b) + b := by ring
    _ = 0 + b := by rw [h]
    _ = b := zero_add b

private theorem add_sq_two {F : Type} [Field F] [CharP F 2] (a b : F) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  calc (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by ring
    _ = a ^ 2 + 0 * a * b + b ^ 2 := by rw [h2]
    _ = a ^ 2 + b ^ 2 := by ring

private theorem add_pow_two_pow_two {F : Type} [Field F] [CharP F 2] (k : ℕ) (a b : F) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq_two]

private theorem pow_two_pow_inj_two {F : Type} [Field F] [CharP F 2] (k : ℕ) {a b : F}
    (h : a ^ (2 ^ k) = b ^ (2 ^ k)) : a = b := by
  apply eq_of_add_eq_zero_two
  have h0 : (a + b) ^ (2 ^ k) = 0 := by
    rw [add_pow_two_pow_two, h, add_self_eq_zero_two]
  exact eq_zero_of_pow_eq_zero h0

private theorem pow_two_pow_eq_self {F : Type} [Field F] [Fintype F] {m : ℕ}
    (hcard : Fintype.card F = 2 ^ m) (x : F) : x ^ (2 ^ m) = x := by
  rw [← hcard]
  exact FiniteField.pow_card x

private theorem pow_two_pow_sub_one {F : Type} [Field F] [Fintype F] {m : ℕ}
    (hcard : Fintype.card F = 2 ^ m) {x : F} (hx : x ≠ 0) : x ^ (2 ^ m - 1) = 1 := by
  rw [← hcard]
  exact FiniteField.pow_card_sub_one_eq_one x hx

theorem prove_claim_1 : claim_1 := by
  intro m hm_odd hm_gt F _ _ hcard
  have hm_pos : 0 < m := by omega
  have : CharP F 2 := charP_two_of_card_two_pow hm_pos hcard
  obtain ⟨t, ht⟩ := hm_odd
  have ht_pos : 1 ≤ t := by omega
  have hm_half1 : (m + 1) / 2 = t + 1 := by omega
  set r := 2 ^ t with hr_def
  have hr_ge2 : 2 ≤ r := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht_pos
    simpa [hr_def] using this
  have h2r : 2 ^ ((m + 1) / 2) = 2 * r := by
    rw [hm_half1, pow_succ, mul_comm]
  have h2m : 2 ^ m = 2 * r * r := by
    rw [ht, pow_succ, show 2 * t = t + t by omega, pow_add, ← hr_def]
    ring
  have hpow_card : ∀ x : F, x ^ (2 * r * r) = x := by
    intro x
    rw [← h2m]
    exact pow_two_pow_eq_self hcard x
  have hpow_2r_2r : ∀ x : F, (x ^ (2 * r)) ^ (2 * r) = x ^ 2 := by
    intro x
    rw [← pow_mul]
    have heq : 2 * r * (2 * r) = 2 * r * r * 2 := by ring
    rw [heq, pow_mul, hpow_card]
  have hpow_r_2r : ∀ x : F, (x ^ r) ^ (2 * r) = x := by
    intro x
    rw [← pow_mul]
    have heq : r * (2 * r) = 2 * r * r := by ring
    rw [heq, hpow_card]
  apply Finite.injective_iff_bijective.mp
  intro x1 x2 hfx
  dsimp only at hfx
  set a := x1 + x1 ^ (2 ^ ((m + 1) / 2) - 1) + x1 ^ (2 ^ m - 2 ^ ((m + 1) / 2) + 1) with ha_def
  have hf_eq : ∀ x : F, x ≠ 0 →
      x + x ^ (2 ^ ((m + 1) / 2) - 1) + x ^ (2 ^ m - 2 ^ ((m + 1) / 2) + 1) = a →
      let y := (x ^ (r - 1)) ^ 2
      y ≠ 0 ∧ a * y ^ (r + 1) + y ^ r + y + 1 = 0 := by
    intro x hx hfa
    have hpow1 : x ^ (2 * r * r - 1) = 1 := by
      rw [← h2m]
      exact pow_two_pow_sub_one hcard hx
    set v := x ^ (r - 1)
    have hv0 : v ≠ 0 := pow_ne_zero _ hx
    set y := v ^ 2
    have hy0 : y ≠ 0 := pow_ne_zero _ hv0
    refine ⟨hy0, ?_⟩
    have hv_inv : v ^ (2 * r + 2) * x = 1 := by
      dsimp [v]
      rw [← pow_mul, ← pow_succ]
      have heq : (r - 1) * (2 * r + 2) + 1 = 2 * r * r - 1 := by
        zify [show 1 ≤ r by omega, show 1 ≤ 2 * r * r by nlinarith]
        ring
      rw [heq, hpow1]
    have hy_inv : y ^ (r + 1) * x = 1 := by
      dsimp [y]
      rw [← pow_mul]
      have heq : 2 * (r + 1) = 2 * r + 2 := by ring
      rw [heq, hv_inv]
    have hx_term2 : x ^ (2 ^ ((m + 1) / 2) - 1) = x * y := by
      dsimp [y, v]
      rw [← pow_mul, ← pow_succ', h2r]
      congr 1
      omega
    have hx_term3 : x ^ (2 ^ m - 2 ^ ((m + 1) / 2) + 1) = x * y ^ r := by
      dsimp [y, v]
      rw [← pow_mul, ← pow_mul, ← pow_succ', h2m, h2r]
      congr 1
      zify [show 1 ≤ r by omega, show 2 * r ≤ 2 * r * r by nlinarith]
      ring
    have hsum : x * (1 + y + y ^ r) = a := by
      rw [← hfa, hx_term2, hx_term3]
      ring
    have hmul : a * y ^ (r + 1) = 1 + y + y ^ r := by
      calc a * y ^ (r + 1) = x * (1 + y + y ^ r) * y ^ (r + 1) := by rw [hsum]
        _ = (y ^ (r + 1) * x) * (1 + y + y ^ r) := by ring
        _ = 1 * (1 + y + y ^ r) := by rw [hy_inv]
        _ = 1 + y + y ^ r := one_mul _
    calc a * y ^ (r + 1) + y ^ r + y + 1
        = (1 + y + y ^ r) + y ^ r + y + 1 := by rw [hmul]
      _ = (1 + 1) + (y + y) + (y ^ r + y ^ r) := by ring
      _ = 0 := by simp [add_self_eq_zero_two]
  have hy_inj : ∀ u1 u2 : F, u1 ≠ 0 → u2 ≠ 0 →
      (u1 ^ (r - 1)) ^ 2 = (u2 ^ (r - 1)) ^ 2 → u1 = u2 := by
    intro u1 u2 hu1 hu2 heq
    have h1 : (u1 ^ (r - 1)) ^ (2 * r + 2) * u1 = 1 := by
      rw [← pow_mul, ← pow_succ]
      have hidx : (r - 1) * (2 * r + 2) + 1 = 2 * r * r - 1 := by
        zify [show 1 ≤ r by omega, show 1 ≤ 2 * r * r by nlinarith]
        ring
      rw [hidx, ← h2m]
      exact pow_two_pow_sub_one hcard hu1
    have h2 : (u2 ^ (r - 1)) ^ (2 * r + 2) * u2 = 1 := by
      rw [← pow_mul, ← pow_succ]
      have hidx : (r - 1) * (2 * r + 2) + 1 = 2 * r * r - 1 := by
        zify [show 1 ≤ r by omega, show 1 ≤ 2 * r * r by nlinarith]
        ring
      rw [hidx, ← h2m]
      exact pow_two_pow_sub_one hcard hu2
    have heq2 : (u1 ^ (r - 1)) ^ (2 * r + 2) = (u2 ^ (r - 1)) ^ (2 * r + 2) := by
      have htmp := congrArg (fun z : F => z ^ (r + 1)) heq
      rw [← pow_mul (u1 ^ (r - 1)) 2 (r + 1), ← pow_mul (u2 ^ (r - 1)) 2 (r + 1),
        show 2 * (r + 1) = 2 * r + 2 by ring] at htmp
      exact htmp
    have hne : (u1 ^ (r - 1)) ^ (2 * r + 2) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hu1)
    apply mul_left_cancel₀ hne
    rw [h1, heq2, h2]
  have hzero : ∀ x : F,
      x + x ^ (2 ^ ((m + 1) / 2) - 1) + x ^ (2 ^ m - 2 ^ ((m + 1) / 2) + 1) = 0 → x = 0 := by
    intro x hfx0
    by_contra hx0
    set y := (x ^ (r - 1)) ^ 2
    have hy0 : y ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hx0)
    have h1 : y ^ r + y + 1 = 0 := by
      have hx2 : x ^ (2 ^ ((m + 1) / 2) - 1) = x * y := by
        dsimp [y]
        rw [← pow_mul, ← pow_succ', h2r]
        congr 1; omega
      have hx3 : x ^ (2 ^ m - 2 ^ ((m + 1) / 2) + 1) = x * y ^ r := by
        dsimp [y]
        rw [← pow_mul, ← pow_mul, ← pow_succ', h2m, h2r]
        congr 1
        zify [show 1 ≤ r by omega, show 2 * r ≤ 2 * r * r by nlinarith]
        ring
      have hmul : x * (y ^ r + y + 1) = 0 := by
        calc x * (y ^ r + y + 1) = x + x * y + x * y ^ r := by ring
          _ = x + x ^ (2 ^ ((m + 1) / 2) - 1) + x ^ (2 ^ m - 2 ^ ((m + 1) / 2) + 1) := by
            rw [hx2, hx3]
          _ = 0 := hfx0
      exact (mul_eq_zero.mp hmul).resolve_left hx0
    have h2 : (y ^ r + y + 1) ^ (2 * r) = 0 := by rw [h1, zero_pow (by omega)]
    have h3 : y + y ^ (2 * r) + 1 = 0 := by
      have hexp : 2 * r = 2 ^ (t + 1) := by rw [hr_def, pow_succ, mul_comm]
      rw [hexp] at h2
      rw [add_pow_two_pow_two, add_pow_two_pow_two, one_pow, ← hexp, hpow_r_2r] at h2
      exact h2
    have hsq : (y ^ r + y + 1) ^ 2 = 0 := by rw [h1, zero_pow (by omega)]
    rw [add_sq_two, add_sq_two, one_pow] at hsq
    have hr2 : (y ^ r) ^ 2 = y ^ (2 * r) := by rw [← pow_mul, mul_comm]
    rw [hr2] at hsq
    have hdiff : y ^ 2 + y = 0 := by
      have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
      linear_combination hsq + h3 - (y ^ (2 * r) + 1) * h2eq
    have hfac : y * (y + 1) = 0 := by
      calc y * (y + 1) = y ^ 2 + y := by ring
        _ = 0 := hdiff
    rcases mul_eq_zero.mp hfac with hyz | hy1
    · exact hy0 hyz
    · have hy_eq : y = 1 := eq_of_add_eq_zero_two hy1
      rw [hy_eq, one_pow] at h1
      have h10 : (1 : F) = 0 := by
        calc (1 : F) = (1 + 1) + 1 := by rw [add_self_eq_zero_two, zero_add]
          _ = 1 + 1 + 1 := by ring
          _ = 0 := h1
      exact one_ne_zero h10
  by_cases ha0 : a = 0
  · have hx1 : x1 = 0 := hzero x1 ha0
    have hx2 : x2 = 0 := hzero x2 (hfx.symm.trans ha0)
    rw [hx1, hx2]
  · have hx1_ne : x1 ≠ 0 := by
      intro h; apply ha0
      change x1 + x1 ^ (2 ^ ((m + 1) / 2) - 1) + x1 ^ (2 ^ m - 2 ^ ((m + 1) / 2) + 1) = 0
      rw [h]
      have e1 : 2 ^ ((m + 1) / 2) - 1 ≠ 0 := by rw [h2r]; omega
      have e2 : 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ≠ 0 := by omega
      simp [zero_pow e1, zero_pow e2]
    have hx2_ne : x2 ≠ 0 := by
      intro h; apply ha0; rw [hfx, h]
      have e1 : 2 ^ ((m + 1) / 2) - 1 ≠ 0 := by rw [h2r]; omega
      have e2 : 2 ^ m - 2 ^ ((m + 1) / 2) + 1 ≠ 0 := by omega
      simp [zero_pow e1, zero_pow e2]
    have hy1 := hf_eq x1 hx1_ne rfl
    have hy2 := hf_eq x2 hx2_ne hfx.symm
    apply hy_inj x1 x2 hx1_ne hx2_ne
    set y1 := (x1 ^ (r - 1)) ^ 2
    set y2 := (x2 ^ (r - 1)) ^ 2
    have huniq : ∀ y : F, y ≠ 0 → a * y ^ (r + 1) + y ^ r + y + 1 = 0 →
        (a = 1 → y = 1) ∧ (a ≠ 1 → (a ^ (2 * r) + a) * y ^ r = a + 1) := by
      intro y hy0 heq3
      constructor
      · intro ha1
        rw [ha1, one_mul] at heq3
        have hfac : (y ^ r + 1) * (y + 1) = 0 := by
          calc (y ^ r + 1) * (y + 1) = y ^ (r + 1) + y ^ r + y + 1 := by rw [pow_succ]; ring
            _ = 0 := heq3
        rcases mul_eq_zero.mp hfac with hA | hB
        · have hyr : y ^ r = 1 := eq_of_add_eq_zero_two hA
          rw [hr_def] at hyr
          have : y ^ (2 ^ t) = (1 : F) ^ (2 ^ t) := by rw [one_pow]; exact hyr
          exact pow_two_pow_inj_two t this
        · exact eq_of_add_eq_zero_two hB
      · intro ha1
        have heq4 : a ^ (2 * r) * y ^ (2 * r + 1) + y + y ^ (2 * r) + 1 = 0 := by
          have hpow := congrArg (fun z : F => z ^ (2 * r)) heq3
          rw [zero_pow (by omega)] at hpow
          have hexp : 2 * r = 2 ^ (t + 1) := by rw [hr_def, pow_succ, mul_comm]
          rw [hexp] at hpow
          rw [add_pow_two_pow_two, add_pow_two_pow_two, add_pow_two_pow_two, one_pow,
            ← hexp, mul_pow, hpow_r_2r] at hpow
          have hyr1 : (y ^ (r + 1)) ^ (2 * r) = y ^ (2 * r + 1) := by
            rw [pow_succ, mul_pow, hpow_r_2r, mul_comm, pow_succ]
          rw [hyr1] at hpow
          exact hpow
        have heq5 : a ^ (2 * r) * y ^ (2 * r + 1) + a * y ^ (r + 1) + y ^ (2 * r) + y ^ r = 0 := by
          have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
          linear_combination heq4 + heq3 - (y + 1) * h2eq
        have heq6 : a ^ (2 * r) * y ^ (r + 1) + a * y + y ^ r + 1 = 0 := by
          have hmul : y ^ r * (a ^ (2 * r) * y ^ (r + 1) + a * y + y ^ r + 1) = 0 := by
            have h1 : y ^ r * y ^ (r + 1) = y ^ (2 * r + 1) := by
              rw [← pow_add]; congr 1; omega
            have h2 : y ^ r * y = y ^ (r + 1) := by rw [pow_succ]
            have h3 : y ^ r * y ^ r = y ^ (2 * r) := by rw [← pow_add]; congr 1; omega
            calc y ^ r * (a ^ (2 * r) * y ^ (r + 1) + a * y + y ^ r + 1)
                = a ^ (2 * r) * (y ^ r * y ^ (r + 1)) + a * (y ^ r * y) + (y ^ r * y ^ r) + y ^ r := by ring
              _ = a ^ (2 * r) * y ^ (2 * r + 1) + a * y ^ (r + 1) + y ^ (2 * r) + y ^ r := by
                rw [h1, h2, h3]
              _ = 0 := heq5
          exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hy0)
        have heq7 : y * ((a ^ (2 * r) + a) * y ^ r + (a + 1)) = 0 := by
          have h1 : y * y ^ r = y ^ (r + 1) := by rw [pow_succ, mul_comm]
          have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
          calc y * ((a ^ (2 * r) + a) * y ^ r + (a + 1))
              = (a ^ (2 * r) + a) * (y * y ^ r) + (a + 1) * y := by ring
            _ = (a ^ (2 * r) + a) * y ^ (r + 1) + (a + 1) * y := by rw [h1]
            _ = 0 := by linear_combination heq6 + heq3 - (y ^ r + 1) * h2eq
        have heq8 : (a ^ (2 * r) + a) * y ^ r + (a + 1) = 0 :=
          (mul_eq_zero.mp heq7).resolve_left hy0
        exact eq_of_add_eq_zero_two heq8
    by_cases ha1 : a = 1
    · rw [(huniq y1 hy1.1 hy1.2).1 ha1, (huniq y2 hy2.1 hy2.2).1 ha1]
    · have hcoeff : a ^ (2 * r) + a ≠ 0 := by
        intro h0
        have ha2r : a ^ (2 * r) = a := eq_of_add_eq_zero_two h0
        have ha2 : a ^ 2 = a := by
          have htmp : (a ^ (2 * r)) ^ (2 * r) = a ^ (2 * r) :=
            congrArg (fun z : F => z ^ (2 * r)) ha2r
          rw [hpow_2r_2r, ha2r] at htmp
          exact htmp
        have hfac : a * (a + 1) = 0 := by
          calc a * (a + 1) = a ^ 2 + a := by ring
            _ = a + a := by rw [ha2]
            _ = 0 := add_self_eq_zero_two a
        rcases mul_eq_zero.mp hfac with hz | h1
        · exact ha0 hz
        · exact ha1 (eq_of_add_eq_zero_two h1)
      have heq_yr : y1 ^ r = y2 ^ r := by
        apply mul_left_cancel₀ hcoeff
        rw [(huniq y1 hy1.1 hy1.2).2 ha1, (huniq y2 hy2.1 hy2.2).2 ha1]
      rw [hr_def] at heq_yr
      exact pow_two_pow_inj_two t heq_yr

theorem prove_claim_2 : claim_2 := by
  intro m hm_odd hm_gt F _ _ hcard
  have hm_pos : 0 < m := by omega
  have : CharP F 2 := charP_two_of_card_two_pow hm_pos hcard
  obtain ⟨t, ht⟩ := hm_odd
  have ht_pos : 1 ≤ t := by omega
  have hm_half0 : (m - 1) / 2 = t := by omega
  set r := 2 ^ t with hr_def
  have hr_ge2 : 2 ≤ r := by
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht_pos
    simpa [hr_def] using this
  have h2m : 2 ^ m = 2 * r * r := by
    rw [ht, pow_succ, show 2 * t = t + t by omega, pow_add, ← hr_def]
    ring
  have hpow_card : ∀ x : F, x ^ (2 * r * r) = x := by
    intro x
    rw [← h2m]
    exact pow_two_pow_eq_self hcard x
  have hpow_2r_r : ∀ x : F, (x ^ (2 * r)) ^ r = x := by
    intro x
    rw [← pow_mul]
    exact hpow_card x
  have hpow_r2_2 : ∀ x : F, (x ^ (r * r)) ^ 2 = x := by
    intro x
    rw [← pow_mul]
    have heq : r * r * 2 = 2 * r * r := by ring
    rw [heq, hpow_card]
  apply Finite.injective_iff_bijective.mp
  intro x1 x2 hfx
  dsimp only at hfx
  set a := x1 ^ (2 ^ ((m - 1) / 2) - 1) +
    x1 ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
    x1 ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1) with ha_def
  have hf_eq : ∀ x : F, x ≠ 0 →
      x ^ (2 ^ ((m - 1) / 2) - 1) +
      x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
      x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1) = a →
      a * x ^ (r + 1) + x ^ (2 * r) + x + 1 = 0 := by
    intro x hx hfa
    have hpow1 : x ^ (2 * r * r - 1) = 1 := by
      rw [← h2m]
      exact pow_two_pow_sub_one hcard hx
    have h1 : x ^ (r + 1) * x ^ (2 ^ ((m - 1) / 2) - 1) = x ^ (2 * r) := by
      rw [← pow_add, hm_half0, ← hr_def]
      congr 1; omega
    have h2 : x ^ (r + 1) * x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) = 1 := by
      rw [← pow_add, h2m, hm_half0, ← hr_def]
      have hgt : r + 2 ≤ 2 * r * r := by nlinarith
      have heq : r + 1 + (2 * r * r - r - 2) = 2 * r * r - 1 := by omega
      rw [heq, hpow1]
    have h3 : x ^ (r + 1) * x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1) = x := by
      rw [← pow_add, h2m, hm_half0, ← hr_def]
      have hgt : r + 1 ≤ 2 * r * r := by nlinarith
      have heq : r + 1 + (2 * r * r - r - 1) = 2 * r * r := by omega
      rw [heq, hpow_card]
    have hmul : x ^ (r + 1) * a = x ^ (2 * r) + 1 + x := by
      calc x ^ (r + 1) * a
          = x ^ (r + 1) * (x ^ (2 ^ ((m - 1) / 2) - 1) +
            x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
            x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1)) := by rw [hfa]
        _ = x ^ (r + 1) * x ^ (2 ^ ((m - 1) / 2) - 1) +
            x ^ (r + 1) * x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
            x ^ (r + 1) * x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1) := by ring
        _ = x ^ (2 * r) + 1 + x := by rw [h1, h2, h3]
    calc a * x ^ (r + 1) + x ^ (2 * r) + x + 1
        = (x ^ (2 * r) + 1 + x) + x ^ (2 * r) + x + 1 := by rw [mul_comm, hmul]
      _ = (x ^ (2 * r) + x ^ (2 * r)) + (x + x) + (1 + 1) := by ring
      _ = 0 := by simp [add_self_eq_zero_two]
  have hzero : ∀ x : F,
      x ^ (2 ^ ((m - 1) / 2) - 1) +
      x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
      x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1) = 0 → x = 0 := by
    intro x hfx0
    by_contra hx0
    have hA : x ^ (2 * r) + x + 1 = 0 := by
      have hpow1 : x ^ (2 * r * r - 1) = 1 := by
        rw [← h2m]
        exact pow_two_pow_sub_one hcard hx0
      have h1 : x ^ (r + 1) * x ^ (2 ^ ((m - 1) / 2) - 1) = x ^ (2 * r) := by
        rw [← pow_add, hm_half0, ← hr_def]; congr 1; omega
      have h2 : x ^ (r + 1) * x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) = 1 := by
        rw [← pow_add, h2m, hm_half0, ← hr_def]
        have hgt : r + 2 ≤ 2 * r * r := by nlinarith
        have heq : r + 1 + (2 * r * r - r - 2) = 2 * r * r - 1 := by omega
        rw [heq, hpow1]
      have h3 : x ^ (r + 1) * x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1) = x := by
        rw [← pow_add, h2m, hm_half0, ← hr_def]
        have hgt : r + 1 ≤ 2 * r * r := by nlinarith
        have heq : r + 1 + (2 * r * r - r - 1) = 2 * r * r := by omega
        rw [heq, hpow_card]
      calc x ^ (2 * r) + x + 1
          = x ^ (r + 1) * (x ^ (2 ^ ((m - 1) / 2) - 1) +
            x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
            x ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1)) := by
            rw [mul_add, mul_add, h1, h2, h3]; ring
        _ = x ^ (r + 1) * 0 := by rw [hfx0]
        _ = 0 := mul_zero _
    have hB : x + x ^ r + 1 = 0 := by
      have hpow := congrArg (fun z : F => z ^ r) hA
      rw [zero_pow (by omega), hr_def, add_pow_two_pow_two, add_pow_two_pow_two, one_pow,
        ← hr_def, hpow_2r_r] at hpow
      exact hpow
    have hdiff : x ^ (2 * r) + x ^ r = 0 := by
      have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
      linear_combination hA + hB - (x + 1) * h2eq
    have hfac : x ^ r * (x ^ r + 1) = 0 := by
      calc x ^ r * (x ^ r + 1) = x ^ (r + r) + x ^ r := by rw [mul_add, ← pow_add, mul_one]
        _ = x ^ (2 * r) + x ^ r := by congr 2; omega
        _ = 0 := hdiff
    have hxr1 : x ^ r = 1 := eq_of_add_eq_zero_two ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ hx0))
    have hx1 : x = 1 := by
      rw [hr_def] at hxr1
      have : x ^ (2 ^ t) = (1 : F) ^ (2 ^ t) := by rw [one_pow]; exact hxr1
      exact pow_two_pow_inj_two t this
    rw [hx1, one_pow] at hA
    have h10 : (1 : F) = 0 := by
      calc (1 : F) = (1 + 1) + 1 := by rw [add_self_eq_zero_two, zero_add]
        _ = 1 + 1 + 1 := by ring
        _ = 0 := hA
    exact one_ne_zero h10
  by_cases ha0 : a = 0
  · rw [hzero x1 ha0, hzero x2 (hfx.symm.trans ha0)]
  · have he1 : 2 ^ ((m - 1) / 2) - 1 ≠ 0 := by rw [hm_half0, ← hr_def]; omega
    have he2 : 2 ^ m - 2 ^ ((m - 1) / 2) - 2 ≠ 0 := by
      rw [h2m, hm_half0, ← hr_def]
      have : r + 2 < 2 * r * r := by nlinarith
      omega
    have he3 : 2 ^ m - 2 ^ ((m - 1) / 2) - 1 ≠ 0 := by
      rw [h2m, hm_half0, ← hr_def]
      have : r + 1 < 2 * r * r := by nlinarith
      omega
    have hx1_ne : x1 ≠ 0 := by
      intro h; apply ha0
      change x1 ^ (2 ^ ((m - 1) / 2) - 1) + x1 ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 2) +
        x1 ^ (2 ^ m - 2 ^ ((m - 1) / 2) - 1) = 0
      rw [h]
      simp [zero_pow he1, zero_pow he2, zero_pow he3]
    have hx2_ne : x2 ≠ 0 := by
      intro h; apply ha0; rw [hfx, h]
      simp [zero_pow he1, zero_pow he2, zero_pow he3]
    have hsolve : ∀ x : F, x ≠ 0 → a * x ^ (r + 1) + x ^ (2 * r) + x + 1 = 0 →
        a ^ (2 * r) * x = ((a ^ (2 * r) + 1) / a) ^ 2 + 1 := by
      intro x hx hA
      have hB : a ^ r * x ^ (r * r + r) + x + x ^ r + 1 = 0 := by
        have hpow := congrArg (fun z : F => z ^ r) hA
        rw [zero_pow (by omega), hr_def, add_pow_two_pow_two, add_pow_two_pow_two,
          add_pow_two_pow_two, one_pow, ← hr_def, mul_pow, hpow_2r_r] at hpow
        have heq : (x ^ (r + 1)) ^ r = x ^ (r * r + r) := by
          rw [← pow_mul]; congr 1; ring
        rw [heq] at hpow
        exact hpow
      have hC : a ^ r * x ^ (r * r) + a * x + x ^ r + 1 = 0 := by
        have hmul : x ^ r * (a ^ r * x ^ (r * r) + a * x + x ^ r + 1) = 0 := by
          have h1 : x ^ r * x ^ (r * r) = x ^ (r * r + r) := by rw [← pow_add]; congr 1; ring
          have h2 : x ^ r * x = x ^ (r + 1) := by rw [pow_succ]
          have h3 : x ^ r * x ^ r = x ^ (2 * r) := by rw [← pow_add]; congr 1; omega
          have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
          calc x ^ r * (a ^ r * x ^ (r * r) + a * x + x ^ r + 1)
              = a ^ r * (x ^ r * x ^ (r * r)) + a * (x ^ r * x) + (x ^ r * x ^ r) + x ^ r := by ring
            _ = a ^ r * x ^ (r * r + r) + a * x ^ (r + 1) + x ^ (2 * r) + x ^ r := by rw [h1, h2, h3]
            _ = 0 := by linear_combination hB + hA - (x + 1) * h2eq
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hx)
      have hD : a ^ (2 * r) * x + a ^ 2 * x ^ 2 + x ^ (2 * r) + 1 = 0 := by
        have hsq := congrArg (fun z : F => z ^ 2) hC
        rw [zero_pow (by omega), add_sq_two, add_sq_two, add_sq_two, one_pow,
          mul_pow, mul_pow, hpow_r2_2] at hsq
        have h1 : (a ^ r) ^ 2 = a ^ (2 * r) := by rw [← pow_mul, mul_comm]
        have h2 : (x ^ r) ^ 2 = x ^ (2 * r) := by rw [← pow_mul, mul_comm]
        rw [h1, h2] at hsq
        exact hsq
      have hE : a * x ^ r + a ^ 2 * x + (a ^ (2 * r) + 1) = 0 := by
        have hmul : x * (a * x ^ r + a ^ 2 * x + (a ^ (2 * r) + 1)) = 0 := by
          have h1 : x * x ^ r = x ^ (r + 1) := by rw [pow_succ, mul_comm]
          have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
          calc x * (a * x ^ r + a ^ 2 * x + (a ^ (2 * r) + 1))
              = a * (x * x ^ r) + a ^ 2 * x ^ 2 + a ^ (2 * r) * x + x := by ring
            _ = a * x ^ (r + 1) + a ^ 2 * x ^ 2 + a ^ (2 * r) * x + x := by rw [h1]
            _ = 0 := by linear_combination hA + hD - (x ^ (2 * r) + 1) * h2eq
        exact (mul_eq_zero.mp hmul).resolve_left hx
      set c := (a ^ (2 * r) + 1) / a
      have hac : a * c = a ^ (2 * r) + 1 := mul_div_cancel₀ _ ha0
      have hxr : x ^ r = a * x + c := by
        apply mul_left_cancel₀ ha0
        apply eq_of_add_eq_zero_two
        calc a * x ^ r + a * (a * x + c)
            = a * x ^ r + a ^ 2 * x + a * c := by ring
          _ = a * x ^ r + a ^ 2 * x + (a ^ (2 * r) + 1) := by rw [hac]
          _ = 0 := hE
      have hx2r : x ^ (2 * r) = a ^ 2 * x ^ 2 + c ^ 2 := by
        have : x ^ (2 * r) = (x ^ r) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [this, hxr, add_sq_two, mul_pow]
      have hxr1 : x ^ (r + 1) = a * x ^ 2 + c * x := by
        rw [pow_succ, hxr]; ring
      have hfinal : a ^ (2 * r) * x + (c ^ 2 + 1) = 0 := by
        have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
        have hA' : a * (a * x ^ 2 + c * x) + (a ^ 2 * x ^ 2 + c ^ 2) + x + 1 = 0 := by
          rw [← hxr1, ← hx2r]; exact hA
        linear_combination hA' - x * hac - (a ^ 2 * x ^ 2 + x) * h2eq
      exact eq_of_add_eq_zero_two hfinal
    have h1 := hsolve x1 hx1_ne (hf_eq x1 hx1_ne rfl)
    have h2 := hsolve x2 hx2_ne (hf_eq x2 hx2_ne hfx.symm)
    apply mul_left_cancel₀ (pow_ne_zero (2 * r) ha0)
    rw [h1, h2]

theorem refute_claim_3 : ¬ claim_3 := by
  intro h
  have h1 := h 1 ⟨0, rfl⟩ Nat.one_pos (ZMod 2) (by decide)
  have hinj := h1.1
  have heq : (0 : ZMod 2) + (0 : ZMod 2) ^ 3 + (0 : ZMod 2) ^ (2 ^ 1 + 2 - 2 ^ ((1 + 3) / 2)) =
      (1 : ZMod 2) + (1 : ZMod 2) ^ 3 + (1 : ZMod 2) ^ (2 ^ 1 + 2 - 2 ^ ((1 + 3) / 2)) := by
    decide
  have h01 : (0 : ZMod 2) = (1 : ZMod 2) := hinj heq
  exact zero_ne_one h01

theorem prove_claim_4 : claim_4 := by
  intro m hm F _ _ hcard u v hu
  have : CharP F 2 := charP_two_of_card_two_pow hm hcard
  have htr_tele : ∀ y : F, (∑ i ∈ Finset.range m, (y ^ 2 + y) ^ (2 ^ i)) = 0 := by
    intro y
    have hstep : ∀ n : ℕ, (∑ i ∈ Finset.range n, (y ^ 2 + y) ^ (2 ^ i)) = y ^ (2 ^ n) + y := by
      intro n
      induction n with
      | zero => simp [add_self_eq_zero_two]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, add_pow_two_pow_two]
        have hpow : (y ^ 2) ^ (2 ^ n) = y ^ (2 ^ (n + 1)) := by
          rw [← pow_mul, pow_succ, mul_comm]
        rw [hpow]
        calc (y ^ (2 ^ n) + y) + (y ^ (2 ^ (n + 1)) + y ^ (2 ^ n))
            = y ^ (2 ^ (n + 1)) + y + (y ^ (2 ^ n) + y ^ (2 ^ n)) := by ring
          _ = y ^ (2 ^ (n + 1)) + y := by rw [add_self_eq_zero_two, add_zero]
    rw [hstep m, pow_two_pow_eq_self hcard y, add_self_eq_zero_two]
  constructor
  · rintro ⟨x, hx⟩
    have hy : (x / u) ^ 2 + (x / u) = v / u ^ 2 := by
      apply eq_of_add_eq_zero_two
      field_simp [hu]
      linear_combination hx
    rw [← hy]
    exact htr_tele (x / u)
  · intro htr0
    classical
    let g : F →+ F :=
      { toFun := fun y => y ^ 2 + y
        map_zero' := by simp
        map_add' := fun a b => by rw [add_sq_two]; ring }
    let tr : F →+ F :=
      { toFun := fun z => ∑ i ∈ Finset.range m, z ^ (2 ^ i)
        map_zero' := by
          apply Finset.sum_eq_zero
          intro i _
          exact zero_pow (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos i))
        map_add' := fun a b => by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          exact add_pow_two_pow_two i a b }
    have hker_g : ∀ y : F, g y = 0 ↔ y = 0 ∨ y = 1 := by
      intro y
      change y ^ 2 + y = 0 ↔ y = 0 ∨ y = 1
      constructor
      · intro h0
        have hfac : y * (y + 1) = 0 := by
          calc y * (y + 1) = y ^ 2 + y := by ring
            _ = 0 := h0
        rcases mul_eq_zero.mp hfac with hz | h1
        · exact Or.inl hz
        · exact Or.inr (eq_of_add_eq_zero_two h1)
      · rintro (rfl | rfl)
        · simp
        · simp [add_self_eq_zero_two]
    have hcard_im : (Finset.univ.image g).card * 2 = 2 ^ m := by
      have hfib : ∀ c ∈ Finset.univ.image g,
          (Finset.univ.filter (fun y : F => g y = c)).card = 2 := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨y0, _, rfl⟩
        have hset : Finset.univ.filter (fun y : F => g y = g y0) = ({y0, y0 + 1} : Finset F) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hgy
            have hdiff : g (y + y0) = 0 := by
              rw [map_add, hgy, add_self_eq_zero_two]
            rcases (hker_g (y + y0)).mp hdiff with h0 | h1
            · exact Or.inl (eq_of_add_eq_zero_two h0)
            · right
              apply eq_of_add_eq_zero_two
              calc y + (y0 + 1) = (y + y0) + 1 := by ring
                _ = 1 + 1 := by rw [h1]
                _ = 0 := add_self_eq_zero_two 1
          · rintro (rfl | rfl)
            · rfl
            · rw [map_add]
              have h1 : g 1 = 0 := (hker_g 1).mpr (Or.inr rfl)
              rw [h1, add_zero]
        rw [hset, Finset.card_pair]
        intro h
        have h0 : (1 : F) = 0 := by
          have := congrArg (fun z => y0 + z) h
          rw [add_self_eq_zero_two, ← add_assoc, add_self_eq_zero_two, zero_add] at this
          exact this.symm
        exact one_ne_zero h0
      have hsum := Finset.card_eq_sum_card_fiberwise (f := g) (s := Finset.univ)
        (t := Finset.univ.image g) (fun x _ => Finset.mem_image_of_mem g (Finset.mem_univ x))
      rw [Finset.card_univ, hcard] at hsum
      rw [Finset.sum_congr rfl (fun c hc => hfib c hc), Finset.sum_const, smul_eq_mul] at hsum
      exact hsum.symm
    have hcard_im_eq : (Finset.univ.image g).card = 2 ^ (m - 1) := by
      have h2m : 2 ^ m = 2 ^ (m - 1) * 2 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      omega
    have hsub : Finset.univ.image g ⊆ Finset.univ.filter (fun z : F => tr z = 0) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, _, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact htr_tele y
    let P : Polynomial F := ∑ i ∈ Finset.range m, Polynomial.X ^ (2 ^ i)
    have hP_eval : ∀ z : F, P.eval z = tr z := by
      intro z
      dsimp [P, tr]
      change Polynomial.evalRingHom z (∑ i ∈ Finset.range m, Polynomial.X ^ (2 ^ i)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp
    have hP_deg : P.natDegree = 2 ^ (m - 1) := by
      dsimp [P]
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1, Finset.sum_range_succ]
      have hlt : (∑ i ∈ Finset.range (m - 1), (Polynomial.X : Polynomial F) ^ (2 ^ i)).natDegree <
          ((Polynomial.X : Polynomial F) ^ (2 ^ (m - 1))).natDegree := by
        rw [Polynomial.natDegree_X_pow]
        rcases Nat.eq_zero_or_pos (m - 1) with h0 | hpos
        · simp [h0]
        · apply lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
          rw [Finset.fold_max_lt]
          refine ⟨Nat.two_pow_pos _, ?_⟩
          intro i hi
          change ((Polynomial.X : Polynomial F) ^ (2 ^ i)).natDegree < 2 ^ (m - 1)
          rw [Polynomial.natDegree_X_pow]
          exact Nat.pow_lt_pow_right (by omega) (Finset.mem_range.mp hi)
      rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
    have hP_ne : P ≠ 0 := by
      intro hP0
      rw [hP0, Polynomial.natDegree_zero] at hP_deg
      exact absurd hP_deg (ne_of_lt (Nat.two_pow_pos _))
    have hcard_ker_tr : (Finset.univ.filter (fun z : F => tr z = 0)).card ≤ 2 ^ (m - 1) := by
      have hsub2 : (Finset.univ.filter (fun z : F => tr z = 0)) ⊆ P.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def, hP_eval]
        exact (Finset.mem_filter.mp hz).2
      calc (Finset.univ.filter (fun z : F => tr z = 0)).card
          ≤ P.roots.toFinset.card := Finset.card_le_card hsub2
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = 2 ^ (m - 1) := hP_deg
    have heq_sets : Finset.univ.image g = Finset.univ.filter (fun z : F => tr z = 0) :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : v / u ^ 2 ∈ Finset.univ.image g := by
      rw [heq_sets]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact htr0
    rcases Finset.mem_image.mp hmem with ⟨y, _, hy⟩
    refine ⟨u * y, ?_⟩
    have hgy : y ^ 2 + y = v / u ^ 2 := hy
    have hmul := congrArg (fun z : F => u ^ 2 * z) hgy
    rw [mul_div_cancel₀ v (pow_ne_zero 2 hu)] at hmul
    calc (u * y) ^ 2 + u * (u * y) + v
        = u ^ 2 * (y ^ 2 + y) + v := by ring
      _ = v + v := by rw [hmul]
      _ = 0 := add_self_eq_zero_two v

theorem prove_claim_5 : claim_5 := by
  intro m hm_even hm_ge2 F _ _ hcard
  have hm_pos : 0 < m := by omega
  have : CharP F 2 := charP_two_of_card_two_pow hm_pos hcard
  obtain ⟨k, hk⟩ := hm_even
  have hk_pos : 1 ≤ k := by omega
  have hm_half : m / 2 = k := by omega
  have hm_half2 : (m + 2) / 2 = k + 1 := by omega
  set r := 2 ^ k with hr_def
  have hr_ge2 : 2 ≤ r := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_pos
    simpa [hr_def] using this
  have h2m : 2 ^ m = r * r := by
    rw [hk, pow_add]
  have hpow_card : ∀ x : F, x ^ (r * r) = x := by
    intro x
    rw [← h2m]
    exact pow_two_pow_eq_self hcard x
  have hpow_r_r : ∀ x : F, (x ^ r) ^ r = x := by
    intro x
    rw [← pow_mul]
    exact hpow_card x
  have htr_tele : ∀ z : F, (∑ i ∈ Finset.range k, (z ^ 2 + z) ^ (2 ^ i)) = z ^ r + z := by
    intro z
    have hstep : ∀ n : ℕ, (∑ i ∈ Finset.range n, (z ^ 2 + z) ^ (2 ^ i)) = z ^ (2 ^ n) + z := by
      intro n
      induction n with
      | zero => simp [add_self_eq_zero_two]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, add_pow_two_pow_two]
        have hpow : (z ^ 2) ^ (2 ^ n) = z ^ (2 ^ (n + 1)) := by
          rw [← pow_mul, pow_succ, mul_comm]
        rw [hpow]
        calc (z ^ (2 ^ n) + z) + (z ^ (2 ^ (n + 1)) + z ^ (2 ^ n))
            = z ^ (2 ^ (n + 1)) + z + (z ^ (2 ^ n) + z ^ (2 ^ n)) := by ring
          _ = z ^ (2 ^ (n + 1)) + z := by rw [add_self_eq_zero_two, add_zero]
    rw [hstep k, ← hr_def]
  have htr_add : ∀ z1 z2 : F,
      (∑ i ∈ Finset.range k, (z1 + z2) ^ (2 ^ i)) =
      (∑ i ∈ Finset.range k, z1 ^ (2 ^ i)) + (∑ i ∈ Finset.range k, z2 ^ (2 ^ i)) := by
    intro z1 z2
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact add_pow_two_pow_two i z1 z2
  have he1_ne : 2 ^ ((m + 2) / 2) - 1 ≠ 0 := by
    rw [hm_half2]
    have h4 : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have he2_ne : 2 ^ m - 2 ^ (m / 2) + 1 ≠ 0 := by omega
  apply Finite.injective_iff_bijective.mp
  intro x1 x2 hfx
  dsimp only at hfx
  set a := x1 + x1 ^ (2 ^ ((m + 2) / 2) - 1) + x1 ^ (2 ^ m - 2 ^ (m / 2) + 1)
  have hf_shift : ∀ x : F,
      x + x ^ (2 ^ ((m + 2) / 2) - 1) + x ^ (2 ^ m - 2 ^ (m / 2) + 1) = a →
      x ^ r + x = a ^ r + a := by
    intro x hfa
    have hfa_r := congrArg (fun z : F => z ^ r) hfa
    rw [hr_def, add_pow_two_pow_two, add_pow_two_pow_two, ← hr_def] at hfa_r
    have h1 : (x ^ (2 ^ ((m + 2) / 2) - 1)) ^ r = x ^ (2 ^ m - 2 ^ (m / 2) + 1) := by
      by_cases hx : x = 0
      · rw [hx, zero_pow he1_ne, zero_pow (by omega), zero_pow he2_ne]
      · have hpow1 : x ^ (r * r - 1) = 1 := by rw [← h2m]; exact pow_two_pow_sub_one hcard hx
        rw [← pow_mul, hm_half2, h2m, hm_half, ← hr_def]
        have heq1 : (2 ^ (k + 1) - 1) * r = (r * r - 1) + (r * r - r + 1) := by
          have h2k1 : 2 ^ (k + 1) = 2 * r := by rw [pow_succ, mul_comm, ← hr_def]
          rw [h2k1]
          zify [show 1 ≤ 2 * r by omega, show 1 ≤ r * r by nlinarith, show r ≤ r * r by nlinarith]
          ring
        rw [heq1, pow_add, hpow1, one_mul]
    have h2 : (x ^ (2 ^ m - 2 ^ (m / 2) + 1)) ^ r = x ^ (2 ^ ((m + 2) / 2) - 1) := by
      rw [← h1, hpow_r_r]
    rw [h1, h2] at hfa_r
    have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
    linear_combination hfa_r + hfa -
      (x ^ (2 ^ ((m + 2) / 2) - 1) + x ^ (2 ^ m - 2 ^ (m / 2) + 1)) * h2eq
  by_cases ha_sub : a ^ r = a
  · have hfix : ∀ x : F,
        x + x ^ (2 ^ ((m + 2) / 2) - 1) + x ^ (2 ^ m - 2 ^ (m / 2) + 1) = a → x = a := by
      intro x hfa
      have hxr : x ^ r = x := by
        have hsh := hf_shift x hfa
        rw [ha_sub, add_self_eq_zero_two] at hsh
        exact eq_of_add_eq_zero_two hsh
      by_cases hx : x = 0
      · rw [hx, zero_pow he1_ne, zero_pow he2_ne, add_zero, add_zero] at hfa
        rw [hx]
        exact hfa
      · have hx_r1 : x ^ (r - 1) = 1 := by
          apply mul_left_cancel₀ hx
          rw [mul_one, ← pow_succ', show r - 1 + 1 = r by omega, hxr]
        have h1 : x ^ (2 ^ ((m + 2) / 2) - 1) = x := by
          rw [hm_half2]
          have h2k1 : 2 ^ (k + 1) - 1 = (r - 1) * 2 + 1 := by
            rw [pow_succ, mul_comm, ← hr_def]; omega
          rw [h2k1, pow_succ, pow_mul, hx_r1, one_pow, one_mul]
        have h2 : x ^ (2 ^ m - 2 ^ (m / 2) + 1) = x := by
          rw [h2m, hm_half, ← hr_def]
          have heq : r * r - r + 1 = (r - 1) * r + 1 := by
            zify [show 1 ≤ r by omega, show r ≤ r * r by nlinarith]; ring
          rw [heq, pow_succ, pow_mul, hx_r1, one_pow, one_mul]
        rw [h1, h2] at hfa
        calc x = x + (x + x) := by rw [add_self_eq_zero_two, add_zero]
          _ = x + x + x := by ring
          _ = a := hfa
    rw [hfix x1 rfl, hfix x2 hfx.symm]
  · set u := a + a ^ r
    have hu0 : u ≠ 0 := by
      intro h0; exact ha_sub (eq_of_add_eq_zero_two h0).symm
    have hur : u ^ r = u := by
      dsimp [u]
      rw [hr_def, add_pow_two_pow_two, ← hr_def, hpow_r_r, add_comm]
    set b := a ^ 2 + a ^ (r + 1) + (a ^ r) ^ 2
    set c := u * b
    have hcubic : ∀ x : F,
        x + x ^ (2 ^ ((m + 2) / 2) - 1) + x ^ (2 ^ m - 2 ^ (m / 2) + 1) = a →
        (x + a) ^ r = x + a ∧ (x + a) ^ 3 + b * (x + a) + c = 0 := by
      intro x hfa
      have hsh := hf_shift x hfa
      have hyr : (x + a) ^ r = x + a := by
        rw [hr_def, add_pow_two_pow_two, ← hr_def]
        apply eq_of_add_eq_zero_two
        calc (x ^ r + a ^ r) + (x + a) = (x ^ r + x) + (a ^ r + a) := by ring
          _ = (a ^ r + a) + (a ^ r + a) := by rw [hsh]
          _ = 0 := add_self_eq_zero_two _
      refine ⟨hyr, ?_⟩
      have hx0 : x ≠ 0 := by
        intro hx
        rw [hx, zero_pow he1_ne, zero_pow he2_ne, add_zero, add_zero] at hfa
        apply ha_sub
        rw [← hfa, zero_pow (by omega : r ≠ 0)]
      have hpow1 : x ^ (r * r - 1) = 1 := by rw [← h2m]; exact pow_two_pow_sub_one hcard hx0
      have h1 : x ^ (r + 1) * x = x ^ (r + 2) := by rw [← pow_succ]
      have h2 : x ^ (r + 1) * x ^ (2 ^ ((m + 2) / 2) - 1) = (x ^ r) ^ 3 := by
        rw [← pow_add, ← pow_mul, hm_half2]
        congr 1
        have h2k1 : 2 ^ (k + 1) = 2 * r := by rw [pow_succ, mul_comm, ← hr_def]
        rw [h2k1]; omega
      have h3 : x ^ (r + 1) * x ^ (2 ^ m - 2 ^ (m / 2) + 1) = x ^ 3 := by
        rw [← pow_add, h2m, hm_half, ← hr_def]
        have heq : r + 1 + (r * r - r + 1) = (r * r - 1) + 3 := by
          zify [show 1 ≤ r by omega, show r ≤ r * r by nlinarith, show 1 ≤ r * r by nlinarith]
          ring
        rw [heq, pow_add, hpow1, one_mul]
      have h4 : x ^ 2 * x ^ r + (x ^ r) ^ 3 + x ^ 3 = a * x * x ^ r := by
        have hmul := congrArg (fun z : F => x ^ (r + 1) * z) hfa
        rw [mul_add, mul_add, h1, h2, h3] at hmul
        have h1' : x ^ (r + 2) = x ^ 2 * x ^ r := by
          rw [← pow_add]; congr 1; omega
        have ha' : x ^ (r + 1) * a = a * x * x ^ r := by rw [pow_succ]; ring
        rw [h1', ha'] at hmul
        exact hmul
      have hxr_eq : x ^ r = x + u := by
        apply eq_of_add_eq_zero_two
        calc x ^ r + (x + u) = (x ^ r + x) + (a + a ^ r) := by ring
          _ = (a ^ r + a) + (a + a ^ r) := by rw [hsh]
          _ = (a + a) + (a ^ r + a ^ r) := by ring
          _ = 0 := by simp [add_self_eq_zero_two]
      rw [hxr_eq] at h4
      have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
      have hpow_ar : a ^ (r + 1) = a * a ^ r := by rw [pow_succ, mul_comm]
      have hzero_poly : x ^ 2 * (x + u) + (x + u) ^ 3 + x ^ 3 + a * x * (x + u) = 0 := by
        rw [h4, add_self_eq_zero_two]
      dsimp [b, c, u] at *
      rw [hpow_ar]
      linear_combination hzero_poly +
        (-x ^ 3 - a * x ^ 2 - 2 * a ^ r * x ^ 2 - 3 * a * a ^ r * x - (a ^ r) ^ 2 * x + a ^ 3) * h2eq
    set y1 := x1 + a with hy1_def
    set y2 := x2 + a with hy2_def
    have hy1 := hcubic x1 rfl
    have hy2 := hcubic x2 hfx.symm
    change y1 ^ r = y1 ∧ y1 ^ 3 + b * y1 + c = 0 at hy1
    change y2 ^ r = y2 ∧ y2 ^ 3 + b * y2 + c = 0 at hy2
    suffices hyeq : y1 = y2 by
      apply eq_of_add_eq_zero_two
      have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
      have hyeq' : x1 + a = x2 + a := hyeq
      linear_combination hyeq' + x2 * h2eq
    by_cases hb0 : b = 0
    · have hc0 : c = 0 := by dsimp [c]; rw [hb0, mul_zero]
      have h1 : y1 ^ 3 = 0 := by
        have := hy1.2; rw [hb0, hc0, zero_mul, add_zero, add_zero] at this; exact this
      have h2 : y2 ^ 3 = 0 := by
        have := hy2.2; rw [hb0, hc0, zero_mul, add_zero, add_zero] at this; exact this
      rw [eq_zero_of_pow_eq_zero h1, eq_zero_of_pow_eq_zero h2]
    · by_contra hne
      have hc0 : c ≠ 0 := mul_ne_zero hu0 hb0
      have hy2_ne : y2 ≠ 0 := by
        intro h0
        have := hy2.2
        rw [h0, zero_pow (by omega), mul_zero, zero_add, zero_add] at this
        exact hc0 this
      have hsub : y1 ^ 2 + y1 * y2 + y2 ^ 2 + b = 0 := by
        have hfac : (y1 + y2) * (y1 ^ 2 + y1 * y2 + y2 ^ 2 + b) = 0 := by
          have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
          linear_combination hy1.2 + hy2.2 + (y1 ^ 2 * y2 + y1 * y2 ^ 2 - c) * h2eq
        have hne_add : y1 + y2 ≠ 0 := by
          intro h0; exact hne (eq_of_add_eq_zero_two h0)
        exact (mul_eq_zero.mp hfac).resolve_left hne_add
      set z := y1 / y2
      have hzr : z ^ r = z := by
        dsimp [z]
        rw [div_pow, hy1.1, hy2.1]
      have hz_eq : z ^ 2 + z = 1 + b / y2 ^ 2 := by
        apply eq_of_add_eq_zero_two
        dsimp [z]
        field_simp [hy2_ne]
        linear_combination hsub
      have htr_left : (∑ i ∈ Finset.range k, (1 + b / y2 ^ 2) ^ (2 ^ i)) = 0 := by
        rw [← hz_eq, htr_tele z, hzr, add_self_eq_zero_two]
      have hby2 : b / y2 ^ 2 = (y2 / u) ^ 2 + (y2 / u) + b / u ^ 2 := by
        have htom2 : b / y2 ^ 2 = y2 / u + b / (u * y2) := by
          apply eq_of_add_eq_zero_two
          field_simp [hy2_ne, hu0]
          linear_combination hy2.2
        have htom3 : b / (u * y2) = (y2 / u) ^ 2 + b / u ^ 2 := by
          apply eq_of_add_eq_zero_two
          field_simp [hy2_ne, hu0]
          linear_combination hy2.2
        rw [htom2, htom3]
        ring
      have hbu2 : 1 + b / u ^ 2 = (a / u) ^ 2 + (a / u) := by
        apply eq_of_add_eq_zero_two
        have h2eq : (2 : F) = 0 := CharP.cast_eq_zero F 2
        have hpow_ar : a ^ (r + 1) = a * a ^ r := by rw [pow_succ, mul_comm]
        field_simp [hu0]
        dsimp [b, u]
        rw [hpow_ar]
        linear_combination (2 * a ^ 2 + 2 * a * a ^ r + (a ^ r) ^ 2) * h2eq
      have htr_right : (∑ i ∈ Finset.range k, (1 + b / y2 ^ 2) ^ (2 ^ i)) = 1 := by
        have hrew : 1 + b / y2 ^ 2 = ((y2 / u) ^ 2 + (y2 / u)) + ((a / u) ^ 2 + (a / u)) := by
          rw [hby2, ← hbu2]; ring
        rw [hrew, htr_add, htr_tele (y2 / u), htr_tele (a / u)]
        have hyu : (y2 / u) ^ r = y2 / u := by rw [div_pow, hy2.1, hur]
        rw [hyu, add_self_eq_zero_two, zero_add, div_pow, hur]
        calc a ^ r / u + a / u = (a + a ^ r) / u := by ring
          _ = u / u := rfl
          _ = 1 := div_self hu0
      rw [htr_left] at htr_right
      exact zero_ne_one htr_right

theorem prove_claim_6 : claim_6 := by
  intro k q m hk hq hq3 hm hm_even F _ _ hcard
  classical
  obtain ⟨s, hs⟩ := hm_even
  have hs_pos : 1 ≤ s := by omega
  have hm_half : m / 2 = s := by omega
  have hq_ge2 : 2 ≤ q := hq.two_le
  set r := q ^ s with hr_def
  have hr_ge2 : 2 ≤ r := by
    have : 2 ^ 1 ≤ q ^ s := (Nat.pow_le_pow_left hq_ge2 1).trans (Nat.pow_le_pow_right (by omega) hs_pos)
    simpa [hr_def] using this
  have hqm : q ^ m = r * r := by rw [hs, pow_add]
  have h3_char : (3 : F) ≠ 0 := by
    have : CharP F (ringChar F) := ringChar.charP F
    obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
    have hne : ringChar F ≠ 3 := by
      intro h3
      have hdvd : 3 ∣ q ^ m := by
        rw [← hcard, hn, h3]
        exact dvd_pow_self 3 (PNat.ne_zero n)
      exact hq3 (Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd)
    intro h0
    have hdvd : ringChar F ∣ 3 := (CharP.cast_eq_zero_iff F (ringChar F) 3).mp h0
    exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  have hcard_units : Fintype.card Fˣ = q ^ m - 1 := by
    rw [Fintype.card_units, hcard]
  have hval_cond : (r + 1).factorization 3 ≤ k.factorization 3 ↔
      (4 ∣ m ∨ q % 3 = 1 ∨
        (m % 4 = 2 ∧ q % 3 = 2 ∧ (r + 1).factorization 3 ≤ k.factorization 3)) := by
    have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hm_mod : 4 ∣ m ∨ m % 4 = 2 := by omega
    constructor
    · intro hle
      rcases hm_mod with h4 | h2
      · exact Or.inl h4
      · rcases hq_mod with hq1 | hq2
        · exact Or.inr (Or.inl hq1)
        · exact Or.inr (Or.inr ⟨h2, hq2, hle⟩)
    · rintro (h4 | hq1 | ⟨_, _, hle⟩)
      · have hs_even : Even s := by
          obtain ⟨t, ht⟩ := h4
          exact ⟨t, by omega⟩
        obtain ⟨t, ht⟩ := hs_even
        have hr_mod1 : r % 3 = 1 := by
          rw [hr_def, ht, pow_add, Nat.mul_mod]
          have hqt : q ^ t % 3 = 1 ∨ q ^ t % 3 = 2 := by
            have : ¬ (3 ∣ q ^ t) := fun h => hq3 (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h)
            omega
          rcases hqt with h1 | h2
          · simp [h1]
          · simp [h2]
        have hndvd : ¬ (3 ∣ r + 1) := by omega
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
      · have hr_mod1 : r % 3 = 1 := by
          rw [hr_def, Nat.pow_mod, hq1, one_pow]
          norm_num
        have hndvd : ¬ (3 ∣ r + 1) := by omega
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact Nat.zero_le _
      · exact hle
  rw [hm_half, ← hr_def, ← hval_cond]
  have hsol_iff : (∃ y : F, y ≠ 0 ∧ y ^ (2 * k) + y ^ k * (y ^ r) ^ k + (y ^ r) ^ (2 * k) = 0) ↔
      ∃ u : Fˣ, orderOf (u ^ ((r - 1) * k)) = 3 := by
    constructor
    · rintro ⟨y, hy0, heq⟩
      let u : Fˣ := Units.mk0 y hy0
      refine ⟨u, ?_⟩
      set z : Fˣ := u ^ ((r - 1) * k)
      have hz_val : (z : F) = (y ^ r / y) ^ k := by
        have h1 : (z : F) = y ^ ((r - 1) * k) := by
          simp [z, u]
        rw [h1, pow_mul]
        congr 1
        rw [eq_div_iff hy0, ← pow_succ, show r - 1 + 1 = r by omega]
      have hz_quad : (z : F) ^ 2 + (z : F) + 1 = 0 := by
        rw [hz_val]
        have hyk0 : y ^ k ≠ 0 := pow_ne_zero k hy0
        have hy2k0 : y ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) hy0
        have hmul : y ^ (2 * k) * (((y ^ r / y) ^ k) ^ 2 + (y ^ r / y) ^ k + 1) = 0 := by
          have h1 : y ^ (2 * k) * ((y ^ r / y) ^ k) ^ 2 = (y ^ r) ^ (2 * k) := by
            rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
            field_simp [hy2k0]
            rw [← pow_mul, ← pow_mul, mul_comm k 2]
          have h2 : y ^ (2 * k) * (y ^ r / y) ^ k = y ^ k * (y ^ r) ^ k := by
            rw [div_pow, show 2 * k = k + k by omega, pow_add]
            field_simp [hyk0]
          calc y ^ (2 * k) * (((y ^ r / y) ^ k) ^ 2 + (y ^ r / y) ^ k + 1)
              = y ^ (2 * k) * ((y ^ r / y) ^ k) ^ 2 + y ^ (2 * k) * (y ^ r / y) ^ k + y ^ (2 * k) := by ring
            _ = (y ^ r) ^ (2 * k) + y ^ k * (y ^ r) ^ k + y ^ (2 * k) := by rw [h1, h2]
            _ = y ^ (2 * k) + y ^ k * (y ^ r) ^ k + (y ^ r) ^ (2 * k) := by ring
            _ = 0 := heq
        exact (mul_eq_zero.mp hmul).resolve_left hy2k0
      have hz3 : z ^ 3 = 1 := by
        ext
        rw [Units.val_pow_eq_pow_val, Units.val_one]
        have : (z : F) ^ 3 - 1 = ((z : F) - 1) * ((z : F) ^ 2 + (z : F) + 1) := by ring
        rw [hz_quad, mul_zero] at this
        exact sub_eq_zero.mp this
      have hz1 : z ≠ 1 := by
        intro h1
        rw [h1, Units.val_one] at hz_quad
        have : (3 : F) = 0 := by
          calc (3 : F) = 1 ^ 2 + 1 + 1 := by norm_num
            _ = 0 := hz_quad
        exact h3_char this
      have hdvd : orderOf z ∣ 3 := orderOf_dvd_of_pow_eq_one hz3
      rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
      · exact absurd (orderOf_eq_one_iff.mp h1) hz1
      · exact h3
    · rintro ⟨u, hord⟩
      refine ⟨(u : F), u.ne_zero, ?_⟩
      set z : Fˣ := u ^ ((r - 1) * k)
      have hz3 : z ^ 3 = 1 := by rw [← hord]; exact pow_orderOf_eq_one z
      have hz1 : z ≠ 1 := by
        intro h1; rw [h1, orderOf_one] at hord; omega
      have hz_quad : (z : F) ^ 2 + (z : F) + 1 = 0 := by
        have hfac : ((z : F) - 1) * ((z : F) ^ 2 + (z : F) + 1) = 0 := by
          have : (z : F) ^ 3 = 1 := by
            rw [← Units.val_pow_eq_pow_val, hz3, Units.val_one]
          calc ((z : F) - 1) * ((z : F) ^ 2 + (z : F) + 1) = (z : F) ^ 3 - 1 := by ring
            _ = 1 - 1 := by rw [this]
            _ = 0 := sub_self 1
        have hne1 : (z : F) - 1 ≠ 0 := by
          intro h0; exact hz1 (Units.ext (sub_eq_zero.mp h0))
        exact (mul_eq_zero.mp hfac).resolve_left hne1
      have hz_val : (z : F) = ((u : F) ^ r / (u : F)) ^ k := by
        have h1 : (z : F) = (u : F) ^ ((r - 1) * k) := by
          simp [z]
        rw [h1, pow_mul]
        congr 1
        rw [eq_div_iff u.ne_zero, ← pow_succ, show r - 1 + 1 = r by omega]
      rw [hz_val] at hz_quad
      have hyk0 : (u : F) ^ k ≠ 0 := pow_ne_zero k u.ne_zero
      have hy2k0 : (u : F) ^ (2 * k) ≠ 0 := pow_ne_zero (2 * k) u.ne_zero
      have h1 : (u : F) ^ (2 * k) * (((u : F) ^ r / (u : F)) ^ k) ^ 2 = ((u : F) ^ r) ^ (2 * k) := by
        rw [div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
        field_simp [hy2k0]
        rw [← pow_mul, ← pow_mul, mul_comm k 2]
      have h2 : (u : F) ^ (2 * k) * ((u : F) ^ r / (u : F)) ^ k = (u : F) ^ k * ((u : F) ^ r) ^ k := by
        rw [div_pow, show 2 * k = k + k by omega, pow_add]
        field_simp [hyk0]
      calc (u : F) ^ (2 * k) + (u : F) ^ k * ((u : F) ^ r) ^ k + ((u : F) ^ r) ^ (2 * k)
          = (u : F) ^ (2 * k) * ((((u : F) ^ r / (u : F)) ^ k) ^ 2 + ((u : F) ^ r / (u : F)) ^ k + 1) := by
            rw [mul_add, mul_add, h1, h2]; ring
        _ = (u : F) ^ (2 * k) * 0 := by rw [hz_quad]
        _ = 0 := mul_zero _
  have hunit_iff : (∃ u : Fˣ, orderOf (u ^ ((r - 1) * k)) = 3) ↔
      k.factorization 3 < (r + 1).factorization 3 := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord_g : orderOf g = q ^ m - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
    set N := q ^ m - 1
    set d := (r - 1) * k
    have hN_eq : N = (r - 1) * (r + 1) := by
      dsimp [N]; rw [hqm]
      zify [show 1 ≤ r by omega, show 1 ≤ r * r by nlinarith]
      ring
    have hgcd_eq : Nat.gcd N d = (r - 1) * Nat.gcd (r + 1) k := by
      rw [hN_eq]; dsimp [d]; rw [Nat.gcd_mul_left]
    have hord_gd : orderOf (g ^ d) = N / Nat.gcd N d := by
      rw [orderOf_pow, hord_g]
    have hex_iff : (∃ u : Fˣ, orderOf (u ^ d) = 3) ↔ 3 ∣ orderOf (g ^ d) := by
      constructor
      · rintro ⟨u, hu⟩
        obtain ⟨a, rfl⟩ := hg u
        have hcomm : (g ^ a) ^ d = (g ^ d) ^ a := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm a (d : ℤ), zpow_mul, zpow_natCast]
        rw [hcomm] at hu
        have hpow1 : ((g ^ d) ^ a) ^ (orderOf (g ^ d)) = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm a, zpow_mul, zpow_natCast,
            pow_orderOf_eq_one, one_zpow]
        have hdvd : orderOf ((g ^ d) ^ a) ∣ orderOf (g ^ d) := orderOf_dvd_of_pow_eq_one hpow1
        rw [hu] at hdvd
        exact hdvd
      · intro h3dvd
        obtain ⟨c, hc⟩ := h3dvd
        refine ⟨g ^ c, ?_⟩
        rw [← pow_mul, mul_comm c d, pow_mul, orderOf_pow, hc]
        have hpos : 0 < orderOf (g ^ d) := orderOf_pos (g ^ d)
        have hc_pos : 0 < c := by nlinarith
        have hgcd : Nat.gcd (3 * c) c = c := Nat.gcd_eq_right (dvd_mul_left c 3)
        rw [hgcd, Nat.mul_div_cancel _ hc_pos]
    rw [hex_iff, hord_gd, hgcd_eq]
    have hdiv_eq : N / ((r - 1) * Nat.gcd (r + 1) k) = (r + 1) / Nat.gcd (r + 1) k := by
      rw [hN_eq, Nat.mul_div_mul_left _ _ (by omega)]
    rw [hdiv_eq]
    have hgcd_dvd : Nat.gcd (r + 1) k ∣ r + 1 := Nat.gcd_dvd_left _ _
    have hgcd_ne : Nat.gcd (r + 1) k ≠ 0 := by
      have : 0 < Nat.gcd (r + 1) k := Nat.gcd_pos_of_pos_right _ hk
      omega
    have hr1_ne : r + 1 ≠ 0 := by omega
    have hquot_ne : (r + 1) / Nat.gcd (r + 1) k ≠ 0 := by
      have hle : Nat.gcd (r + 1) k ≤ r + 1 := Nat.le_of_dvd (by omega) hgcd_dvd
      exact Nat.div_ne_zero_iff.mpr ⟨hgcd_ne, hle⟩
    have hval_div : ((r + 1) / Nat.gcd (r + 1) k).factorization 3 =
        (r + 1).factorization 3 - (Nat.gcd (r + 1) k).factorization 3 := by
      have hmul : (r + 1) / Nat.gcd (r + 1) k * Nat.gcd (r + 1) k = r + 1 :=
        Nat.div_mul_cancel hgcd_dvd
      have hadd := Nat.factorization_mul hquot_ne hgcd_ne
      have h3 := congrArg (fun f : ℕ →₀ ℕ => f 3) hadd
      simp only [Finsupp.coe_add, Pi.add_apply, hmul] at h3
      omega
    have hval_gcd : (Nat.gcd (r + 1) k).factorization 3 =
        min ((r + 1).factorization 3) (k.factorization 3) := by
      apply le_antisymm
      · exact le_min
          ((Nat.prime_three.pow_dvd_iff_le_factorization hr1_ne).mp
            (dvd_trans (Nat.ordProj_dvd _ 3) (Nat.gcd_dvd_left _ _)))
          ((Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp
            (dvd_trans (Nat.ordProj_dvd _ 3) (Nat.gcd_dvd_right _ _)))
      · have hdvd1 : 3 ^ min ((r + 1).factorization 3) (k.factorization 3) ∣ r + 1 :=
          (Nat.prime_three.pow_dvd_iff_le_factorization hr1_ne).mpr (min_le_left _ _)
        have hdvd2 : 3 ^ min ((r + 1).factorization 3) (k.factorization 3) ∣ k :=
          (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_right _ _)
        exact (Nat.prime_three.pow_dvd_iff_le_factorization hgcd_ne).mp (Nat.dvd_gcd hdvd1 hdvd2)
    have h3dvd_iff : 3 ∣ (r + 1) / Nat.gcd (r + 1) k ↔
        1 ≤ ((r + 1) / Nat.gcd (r + 1) k).factorization 3 := by
      simpa using Nat.prime_three.pow_dvd_iff_le_factorization hquot_ne (k := 1)
    rw [h3dvd_iff, hval_div, hval_gcd]
    omega
  constructor
  · intro hall
    by_contra hnot
    have hlt : k.factorization 3 < (r + 1).factorization 3 := by omega
    obtain ⟨y, hy0, heq⟩ := hsol_iff.mpr (hunit_iff.mpr hlt)
    exact hy0 (hall y heq)
  · intro hle y heq
    by_contra hy0
    have hlt := hunit_iff.mp (hsol_iff.mp ⟨y, hy0, heq⟩)
    omega

theorem prove_claim_7 : claim_7 := by
  intro k q m hk hq hq3 hm hm_even F _ _ hcard
  have hlem := prove_claim_6 k q m hk hq hq3 hm hm_even F hcard
  obtain ⟨s, hs⟩ := hm_even
  have hs_pos : 1 ≤ s := by omega
  have hm_half : m / 2 = s := by omega
  have hq_ge2 : 2 ≤ q := hq.two_le
  set r := q ^ s with hr_def
  have hr_ge2 : 2 ≤ r := by
    have : 2 ^ 1 ≤ q ^ s := (Nat.pow_le_pow_left hq_ge2 1).trans (Nat.pow_le_pow_right (by omega) hs_pos)
    simpa [hr_def] using this
  have hqm : q ^ m = r * r := by rw [hs, pow_add]
  have hpow_r_r : ∀ x : F, (x ^ r) ^ r = x := by
    intro x
    rw [← pow_mul, ← hqm, ← hcard]
    exact FiniteField.pow_card x
  have hpow_r_add : ∀ a b : F, (a + b) ^ r = a ^ r + b ^ r := by
    obtain ⟨p, n, hp_prime, hn, hqp⟩ := hq
    have hp : Nat.Prime p := Nat.prime_iff.mpr hp_prime
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have : CharP F p := by
      have hrc : CharP F (ringChar F) := ringChar.charP F
      obtain ⟨t, hp', ht⟩ := FiniteField.card F (ringChar F)
      have hdvd : ringChar F ∣ p ^ (n * m) := by
        rw [pow_mul, hqp, ← hcard, ht]
        exact dvd_pow_self _ (PNat.ne_zero t)
      have heq : ringChar F = p := (Nat.prime_dvd_prime_iff_eq hp' hp).mp (hp'.dvd_of_dvd_pow hdvd)
      rw [← heq]; exact hrc
    have hstep : ∀ d : ℕ, ∀ a b : F, (a + b) ^ (p ^ d) = a ^ (p ^ d) + b ^ (p ^ d) := by
      intro d
      induction d with
      | zero => intro a b; simp
      | succ d ih =>
        intro a b
        rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]
    intro a b
    rw [hr_def, ← hqp, ← pow_mul]
    exact hstep (n * s) a b
  set f : F → F := fun x =>
    x + x ^ (k * q ^ (m / 2) - (k - 1)) + x ^ ((k + 1 : ℤ) - (k : ℤ) * (q ^ (m / 2) : ℤ))
  have hf_nz : ∀ x : F, x ≠ 0 →
      f x * (x ^ (k - 1) * (x ^ r) ^ k) =
      x ^ (2 * k) + x ^ k * (x ^ r) ^ k + (x ^ r) ^ (2 * k) := by
    intro x hx
    dsimp [f]
    rw [hm_half, ← hr_def]
    have hterm1 : x * (x ^ (k - 1) * (x ^ r) ^ k) = x ^ k * (x ^ r) ^ k := by
      rw [← mul_assoc, ← pow_succ', show k - 1 + 1 = k by omega]
    have hterm2 : x ^ (k * r - (k - 1)) * (x ^ (k - 1) * (x ^ r) ^ k) = (x ^ r) ^ (2 * k) := by
      rw [← mul_assoc, ← pow_add, ← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      have hle : k - 1 ≤ k * r := by
        have : k * 1 ≤ k * r := Nat.mul_le_mul_left k (by omega)
        omega
      have h1 : k * r - (k - 1) + (k - 1) = k * r := Nat.sub_add_cancel hle
      rw [h1]
      ring
    have hterm3 : x ^ ((k + 1 : ℤ) - (k : ℤ) * (r : ℤ)) * (x ^ (k - 1) * (x ^ r) ^ k) = x ^ (2 * k) := by
      rw [zpow_sub₀ hx, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, zpow_mul, zpow_natCast, zpow_natCast,
        div_mul_eq_mul_div, ← mul_assoc, ← pow_add]
      have h1 : x ^ (k + 1 + (k - 1)) = x ^ (2 * k) := by congr 1; omega
      have h2 : (x ^ k) ^ r = (x ^ r) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
      rw [h1, ← h2, mul_div_cancel_right₀ _ (pow_ne_zero r (pow_ne_zero k hx))]
    calc (x + x ^ (k * r - (k - 1)) + x ^ ((k + 1 : ℤ) - (k : ℤ) * (r : ℤ))) *
          (x ^ (k - 1) * (x ^ r) ^ k)
        = x * (x ^ (k - 1) * (x ^ r) ^ k) +
          x ^ (k * r - (k - 1)) * (x ^ (k - 1) * (x ^ r) ^ k) +
          x ^ ((k + 1 : ℤ) - (k : ℤ) * (r : ℤ)) * (x ^ (k - 1) * (x ^ r) ^ k) := by ring
      _ = x ^ k * (x ^ r) ^ k + (x ^ r) ^ (2 * k) + x ^ (2 * k) := by rw [hterm1, hterm2, hterm3]
      _ = x ^ (2 * k) + x ^ k * (x ^ r) ^ k + (x ^ r) ^ (2 * k) := by ring
  by_cases hspec : k = 1 ∧ r = 2
  · rcases hspec with ⟨rfl, hr2⟩
    have hq2 : q = 2 := by
      have hle : q ^ 1 ≤ q ^ s := Nat.pow_le_pow_right (by omega) hs_pos
      rw [pow_one, ← hr_def, hr2] at hle
      omega
    have hs1 : s = 1 := by
      have : 2 ^ s = 2 ^ 1 := by simpa [hq2, hr_def] using hr2
      exact Nat.pow_right_injective (by omega) this
    have hm2 : m = 2 := by omega
    have hcond_false : ¬ (4 ∣ m ∨ q % 3 = 1 ∨
        (m % 4 = 2 ∧ q % 3 = 2 ∧ (q ^ (m / 2) + 1).factorization 3 ≤ (1 : ℕ).factorization 3)) := by
      rw [hm2, hq2]
      have hv1 : (1 : ℕ).factorization 3 = 0 := by rw [Nat.factorization_one]; rfl
      have hv3 : (2 ^ (2 / 2) + 1).factorization 3 = 1 := by
        have h3 : 2 ^ (2 / 2) + 1 = 3 := by norm_num
        rw [h3, Nat.Prime.factorization_self Nat.prime_three]
      rw [hv1, hv3]
      omega
    have hf_not_bij : ¬ Function.Bijective f := by
      intro hbij
      have hf0 : f 0 = 1 := by
        dsimp [f]
        rw [hm2, hq2]
        norm_num
      have hf1 : f 1 = 1 := by
        dsimp [f]
        rw [hm2, hq2]
        have : CharP F 2 := by
          rw [hq2] at hcard
          exact charP_two_of_card_two_pow hm hcard
        simp only [one_pow, one_zpow]
        calc (1 : F) + 1 + 1 = (1 + 1) + 1 := by ring
          _ = 0 + 1 := by rw [add_self_eq_zero_two]
          _ = 1 := zero_add 1
      exact zero_ne_one (hbij.1 (hf0.trans hf1.symm))
    exact ⟨fun h => absurd h hf_not_bij, fun h => absurd h hcond_false⟩
  · have hkr_gt : k + 1 < k * r := by
      by_cases hk1 : k = 1
      · have hr3 : 3 ≤ r := by omega
        subst hk1; omega
      · have hk2 : 2 ≤ k := by omega
        have hmul : 2 * k ≤ k * r := by
          rw [mul_comm 2 k]
          exact Nat.mul_le_mul_left k hr_ge2
        omega
    have hexp_neg : (k + 1 : ℤ) - (k : ℤ) * (r : ℤ) < 0 := by omega
    have hf0 : f 0 = 0 := by
      dsimp [f]
      rw [hm_half]
      have h1 : k * q ^ s - (k - 1) ≠ 0 := by rw [← hr_def]; omega
      have h2 : ((k + 1 : ℤ) - (k : ℤ) * ((q ^ s : ℕ) : ℤ)) ≠ 0 := by
        rw [← hr_def]; exact ne_of_lt hexp_neg
      have h2' : ((k + 1 : ℤ) - (k : ℤ) * (q : ℤ) ^ s) ≠ 0 := by
        simpa [Nat.cast_pow] using h2
      rw [zero_pow h1, zero_zpow _ h2', add_zero, add_zero]
    rw [← hlem]
    constructor
    · intro hbij y hy
      by_contra hy0
      have hfy : f y = 0 := by
        have hmul := hf_nz y hy0
        rw [hm_half, ← hr_def] at hy
        rw [hy] at hmul
        exact (mul_eq_zero.mp hmul).resolve_right
          (mul_ne_zero (pow_ne_zero _ hy0) (pow_ne_zero _ (pow_ne_zero _ hy0)))
      exact hy0 (hbij.1 (hfy.trans hf0.symm))
    · intro hall
      apply Finite.injective_iff_bijective.mp
      intro x1 x2 hfx
      set a := f x1
      have hzero : ∀ x : F, f x = 0 → x = 0 := by
        intro x hfx0
        by_contra hx0
        have hmul := hf_nz x hx0
        rw [hfx0, zero_mul] at hmul
        rw [hm_half, ← hr_def] at hall
        exact hx0 (hall x hmul.symm)
      by_cases ha0 : a = 0
      · rw [hzero x1 ha0, hzero x2 (hfx.symm.trans ha0)]
      · have hsolve : ∀ x : F, f x = a →
            (a ^ (2 * k) + a ^ k * (a ^ r) ^ k + (a ^ r) ^ (2 * k)) * x = a ^ (k + 1) * (a ^ r) ^ k := by
          intro x hfxa
          have hx0 : x ≠ 0 := by intro h; apply ha0; rw [← hfxa, h, hf0]
          have hxr0 : x ^ r ≠ 0 := pow_ne_zero r hx0
          have h4 : x ^ (2 * k) + x ^ k * (x ^ r) ^ k + (x ^ r) ^ (2 * k) =
              a * (x ^ (k - 1) * (x ^ r) ^ k) := by
            rw [← hfxa, hf_nz x hx0]
          have h5 : x ^ (2 * k) + x ^ k * (x ^ r) ^ k + (x ^ r) ^ (2 * k) =
              a ^ r * ((x ^ r) ^ (k - 1) * x ^ k) := by
            have hr4 := congrArg (fun z : F => z ^ r) h4
            rw [hpow_r_add, hpow_r_add, mul_pow, mul_pow, mul_pow] at hr4
            have p1 : (x ^ (2 * k)) ^ r = (x ^ r) ^ (2 * k) := by rw [← pow_mul, ← pow_mul, mul_comm]
            have p2 : (x ^ k) ^ r = (x ^ r) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
            have p3 : ((x ^ r) ^ k) ^ r = x ^ k := by rw [← pow_mul, mul_comm k r, pow_mul, hpow_r_r]
            have p4 : ((x ^ r) ^ (2 * k)) ^ r = x ^ (2 * k) := by rw [← pow_mul, mul_comm (2 * k) r, pow_mul, hpow_r_r]
            have p5 : (x ^ (k - 1)) ^ r = (x ^ r) ^ (k - 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
            rw [p1, p2, p3, p4, p5] at hr4
            calc x ^ (2 * k) + x ^ k * (x ^ r) ^ k + (x ^ r) ^ (2 * k)
                = (x ^ r) ^ (2 * k) + (x ^ r) ^ k * x ^ k + x ^ (2 * k) := by ring
              _ = a ^ r * ((x ^ r) ^ (k - 1) * x ^ k) := hr4
          have hcmp : a * x ^ r = a ^ r * x := by
            have heq : a * (x ^ (k - 1) * (x ^ r) ^ k) = a ^ r * ((x ^ r) ^ (k - 1) * x ^ k) :=
              h4.symm.trans h5
            have hfac : (x ^ (k - 1) * (x ^ r) ^ (k - 1)) * (a * x ^ r) =
                (x ^ (k - 1) * (x ^ r) ^ (k - 1)) * (a ^ r * x) := by
              have h1 : x ^ (k - 1) * x = x ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
              have h2 : (x ^ r) ^ (k - 1) * x ^ r = (x ^ r) ^ k := by
                rw [← pow_succ, show k - 1 + 1 = k by omega]
              calc (x ^ (k - 1) * (x ^ r) ^ (k - 1)) * (a * x ^ r)
                  = a * (x ^ (k - 1) * ((x ^ r) ^ (k - 1) * x ^ r)) := by ring
                _ = a * (x ^ (k - 1) * (x ^ r) ^ k) := by rw [h2]
                _ = a ^ r * ((x ^ r) ^ (k - 1) * x ^ k) := heq
                _ = a ^ r * ((x ^ r) ^ (k - 1) * (x ^ (k - 1) * x)) := by rw [h1]
                _ = (x ^ (k - 1) * (x ^ r) ^ (k - 1)) * (a ^ r * x) := by ring
            exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ hxr0)) hfac
          have hxr_sub : x ^ r = a ^ r * x / a := by
            rw [eq_div_iff ha0, mul_comm _ a, hcmp]
          have h7 : (a ^ (2 * k) + a ^ k * (a ^ r) ^ k + (a ^ r) ^ (2 * k)) * x ^ (2 * k) =
              a ^ (k + 1) * (a ^ r) ^ k * x ^ (2 * k - 1) := by
            have hmul := congrArg (fun z : F => a ^ (2 * k) * z) h4
            rw [hxr_sub] at hmul
            have ha2k : a ^ (2 * k) ≠ 0 := pow_ne_zero _ ha0
            have hak : a ^ k ≠ 0 := pow_ne_zero _ ha0
            have h1 : a ^ (2 * k) * (a ^ r * x / a) ^ (2 * k) = (a ^ r) ^ (2 * k) * x ^ (2 * k) := by
              rw [div_pow, mul_pow]; field_simp [ha2k]
            have h2 : a ^ (2 * k) * (x ^ k * (a ^ r * x / a) ^ k) =
                a ^ k * (a ^ r) ^ k * x ^ (2 * k) := by
              rw [div_pow, mul_pow, show 2 * k = k + k by omega, pow_add]
              field_simp [hak]
              ring
            have h3 : a ^ (2 * k) * (a * (x ^ (k - 1) * (a ^ r * x / a) ^ k)) =
                a ^ (k + 1) * (a ^ r) ^ k * x ^ (2 * k - 1) := by
              rw [div_pow, mul_pow, show 2 * k = k + k by omega, pow_add]
              have hxexp : x ^ (k - 1) * x ^ k = x ^ (k + k - 1) := by
                rw [← pow_add]; congr 1; omega
              field_simp [hak]
              rw [pow_succ, ← hxexp]
              ring
            calc (a ^ (2 * k) + a ^ k * (a ^ r) ^ k + (a ^ r) ^ (2 * k)) * x ^ (2 * k)
                = a ^ (2 * k) * x ^ (2 * k) + a ^ k * (a ^ r) ^ k * x ^ (2 * k) +
                  (a ^ r) ^ (2 * k) * x ^ (2 * k) := by ring
              _ = a ^ (2 * k) * (x ^ (2 * k) + x ^ k * (a ^ r * x / a) ^ k +
                  (a ^ r * x / a) ^ (2 * k)) := by rw [mul_add, mul_add, h1, h2]
              _ = a ^ (2 * k) * (a * (x ^ (k - 1) * (a ^ r * x / a) ^ k)) := hmul
              _ = a ^ (k + 1) * (a ^ r) ^ k * x ^ (2 * k - 1) := h3
          have hx2k1 : x ^ (2 * k - 1) * x = x ^ (2 * k) := by
            rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
          apply mul_left_cancel₀ (pow_ne_zero (2 * k - 1) hx0)
          calc x ^ (2 * k - 1) * ((a ^ (2 * k) + a ^ k * (a ^ r) ^ k + (a ^ r) ^ (2 * k)) * x)
              = (a ^ (2 * k) + a ^ k * (a ^ r) ^ k + (a ^ r) ^ (2 * k)) * (x ^ (2 * k - 1) * x) := by ring
            _ = (a ^ (2 * k) + a ^ k * (a ^ r) ^ k + (a ^ r) ^ (2 * k)) * x ^ (2 * k) := by rw [hx2k1]
            _ = a ^ (k + 1) * (a ^ r) ^ k * x ^ (2 * k - 1) := h7
            _ = x ^ (2 * k - 1) * (a ^ (k + 1) * (a ^ r) ^ k) := by ring
        have hdenom : a ^ (2 * k) + a ^ k * (a ^ r) ^ k + (a ^ r) ^ (2 * k) ≠ 0 := by
          intro h0
          rw [hm_half, ← hr_def] at hall
          exact ha0 (hall a h0)
        apply mul_left_cancel₀ hdenom
        rw [hsolve x1 rfl, hsolve x2 hfx.symm]

theorem prove_claim_8 : claim_8 := by
  intro m hm h4 F _ _ hcard
  have hm_even : Even m := by
    obtain ⟨t, ht⟩ := h4
    exact ⟨2 * t, by omega⟩
  have hthm := (prove_claim_7 2 2 m (by omega) Nat.prime_two.isPrimePow (by omega) hm hm_even F hcard).mpr
    (Or.inl h4)
  have hm_ge4 : 4 ≤ m := by
    obtain ⟨t, ht⟩ := h4
    omega
  have hfun : (fun x : F => x + x ^ (2 ^ (m / 2 + 1) - 1) + x ^ (2 ^ m - 2 ^ (m / 2 + 1) + 2)) =
      (fun x : F => x + x ^ (2 * 2 ^ (m / 2) - (2 - 1)) +
        x ^ ((2 + 1 : ℤ) - (2 : ℤ) * (2 ^ (m / 2) : ℤ))) := by
    funext x
    have h2e : 2 * 2 ^ (m / 2) = 2 ^ (m / 2 + 1) := by rw [pow_succ, mul_comm]
    have hle : 2 ^ (m / 2 + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hge4 : 4 ≤ 2 ^ (m / 2 + 1) := by
      have : 2 ^ 2 ≤ 2 ^ (m / 2 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact this
    rw [h2e]
    congr 1
    by_cases hx : x = 0
    · rw [hx]
      have e1 : 2 ^ m - 2 ^ (m / 2 + 1) + 2 ≠ 0 := by omega
      have e2 : ((2 + 1 : ℤ) - (2 : ℤ) * (2 ^ (m / 2) : ℤ)) ≠ 0 := by
        have : (2 : ℤ) * (2 ^ (m / 2) : ℤ) = (2 ^ (m / 2 + 1) : ℤ) := by
          exact_mod_cast h2e
        omega
      rw [zero_pow e1, zero_zpow _ e2]
    · have hpow1 : x ^ (2 ^ m - 1) = 1 := pow_two_pow_sub_one hcard hx
      have hneg : ((2 + 1 : ℤ) - (2 : ℤ) * (2 ^ (m / 2) : ℤ)) =
          ((2 ^ m - 2 ^ (m / 2 + 1) + 2 : ℕ) : ℤ) - ((2 ^ m - 1 : ℕ) : ℤ) := by
        have h2eZ : (2 : ℤ) * (2 ^ (m / 2) : ℤ) = (2 ^ (m / 2 + 1) : ℤ) := by
          exact_mod_cast h2e
        rw [h2eZ]
        zify [hle, show 1 ≤ 2 ^ m by exact Nat.one_le_two_pow]
        ring
      rw [hneg, zpow_sub₀ hx, zpow_natCast, zpow_natCast, hpow1, div_one]
  rw [hfun]
  exact hthm

theorem prove_claim_9 : claim_9 := by
  intro m hm h4 F _ _ hcard
  have hm_even : Even m := by
    obtain ⟨t, ht⟩ := h4
    exact ⟨2 * t, by omega⟩
  have hthm := (prove_claim_7 1 2 m (by omega) Nat.prime_two.isPrimePow (by omega) hm hm_even F hcard).mpr
    (Or.inl h4)
  have hm_ge4 : 4 ≤ m := by
    obtain ⟨t, ht⟩ := h4
    omega
  have hfun : (fun x : F => x + x ^ (2 ^ (m / 2)) + x ^ (2 ^ m - 2 ^ (m / 2) + 1)) =
      (fun x : F => x + x ^ (1 * 2 ^ (m / 2) - (1 - 1)) +
        x ^ ((1 + 1 : ℤ) - (1 : ℤ) * (2 ^ (m / 2) : ℤ))) := by
    funext x
    have hle : 2 ^ (m / 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hge4 : 4 ≤ 2 ^ (m / 2) := by
      have : 2 ^ 2 ≤ 2 ^ (m / 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact this
    have h1 : 1 * 2 ^ (m / 2) - (1 - 1) = 2 ^ (m / 2) := by omega
    rw [h1]
    congr 1
    by_cases hx : x = 0
    · rw [hx]
      have e1 : 2 ^ m - 2 ^ (m / 2) + 1 ≠ 0 := by omega
      have e2 : ((1 + 1 : ℤ) - (1 : ℤ) * (2 ^ (m / 2) : ℤ)) ≠ 0 := by
        have hge4Z : (4 : ℤ) ≤ (2 ^ (m / 2) : ℤ) := by exact_mod_cast hge4
        omega
      rw [zero_pow e1, zero_zpow _ e2]
    · have hpow1 : x ^ (2 ^ m - 1) = 1 := pow_two_pow_sub_one hcard hx
      have hneg : ((1 + 1 : ℤ) - (1 : ℤ) * (2 ^ (m / 2) : ℤ)) =
          ((2 ^ m - 2 ^ (m / 2) + 1 : ℕ) : ℤ) - ((2 ^ m - 1 : ℕ) : ℤ) := by
        zify [hle, show 1 ≤ 2 ^ m by exact Nat.one_le_two_pow]
        ring
      rw [hneg, zpow_sub₀ hx, zpow_natCast, zpow_natCast, hpow1, div_one]
  rw [hfun]
  exact hthm

end Audit.A2489
