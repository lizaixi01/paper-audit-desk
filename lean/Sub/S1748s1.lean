import Mathlib
import Audit.A1748
import Audit.A1748s1

set_option autoImplicit false

namespace Sub.S1748s1

theorem solution : Audit.A1748.claim_1 ↔ Audit.A1748s1.claim_1 := by
  have hrpow_pow : ∀ (x : ℝ) (y : ℝ) (n : ℕ), 0 ≤ x →
      (x ^ y) ^ n = x ^ (y * (n : ℝ)) := by
    intro x y n hx
    rw [← Real.rpow_natCast (x ^ y) n, ← Real.rpow_mul hx]
  have hpow_rpow : ∀ (x : ℝ) (n : ℕ) (y : ℝ), 0 ≤ x →
      (x ^ n) ^ y = x ^ ((n : ℝ) * y) := by
    intro x n y hx
    rw [← Real.rpow_natCast x n, ← Real.rpow_mul hx]
  have e8 : ∀ (a : ℝ), 0 ≤ a → (a ^ (8 / 5 : ℝ)) ^ 5 = a ^ 8 := by
    intro a ha
    rw [hrpow_pow a (8 / 5 : ℝ) 5 ha]
    have hexp : (8 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have e2 : ∀ (a : ℝ), 0 ≤ a → (a ^ (2 / 5 : ℝ)) ^ 5 = a ^ 2 := by
    intro a ha
    rw [hrpow_pow a (2 / 5 : ℝ) 5 ha]
    have hexp : (2 / 5 : ℝ) * ((5 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_natCast]
  have f8 : ∀ (a : ℝ), 0 ≤ a → (a ^ 8) ^ (1 / 5 : ℝ) = a ^ (8 / 5 : ℝ) := by
    intro a ha
    rw [hpow_rpow a 8 (1 / 5 : ℝ) ha]
    have hexp : ((8 : ℕ) : ℝ) * (1 / 5 : ℝ) = (8 / 5 : ℝ) := by norm_num
    rw [hexp]
  have f2 : ∀ (a : ℝ), 0 ≤ a → (a ^ 2) ^ (1 / 5 : ℝ) = a ^ (2 / 5 : ℝ) := by
    intro a ha
    rw [hpow_rpow a 2 (1 / 5 : ℝ) ha]
    have hexp : ((2 : ℕ) : ℝ) * (1 / 5 : ℝ) = (2 / 5 : ℝ) := by norm_num
    rw [hexp]
  have f5 : ∀ (x : ℝ), 0 ≤ x → (x ^ 5) ^ (1 / 5 : ℝ) = x := by
    intro x hx
    rw [hpow_rpow x 5 (1 / 5 : ℝ) hx]
    have hexp : ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = (1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_one]
  have hsqrt_sq : ∀ (a : ℝ), 0 ≤ a → (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    intro a ha
    rw [hpow_rpow a 2 (1 / 2 : ℝ) ha]
    have hexp : ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = (1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_one]
  have hcard_of_sq : ∀ (m p : ℕ), m ^ 2 ≤ p → (m : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) := by
    intro m p hm
    have hreal : (m : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hm
    have h := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m) 2) hreal
      (show (0 : ℝ) ≤ (1 / 2 : ℝ) by norm_num)
    rwa [hsqrt_sq (m : ℝ) (Nat.cast_nonneg m)] at h
  have hsq_of_card : ∀ (m p : ℕ), (m : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) → m ^ 2 ≤ p := by
    intro m p hm
    have h := Real.rpow_le_rpow (Nat.cast_nonneg m) hm
      (show (0 : ℝ) ≤ ((2 : ℕ) : ℝ) by norm_num)
    simp only [Real.rpow_natCast] at h
    have hrhs : ((p : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (p : ℝ) := by
      have hexp : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (1 : ℝ) := by norm_num
      rw [← Real.rpow_natCast ((p : ℝ) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg p), hexp, Real.rpow_one]
    rw [hrhs] at h
    exact_mod_cast h
  have pow5_of_rpow : ∀ (s a b c x y : ℝ), 0 ≤ s → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ x → 0 ≤ y →
      s * (a ^ (8 / 5 : ℝ) * b ^ (2 / 5 : ℝ) * c ^ (2 / 5 : ℝ)) ≤ x * y →
      s ^ 5 * a ^ 8 * b ^ 2 * c ^ 2 ≤ (x * y) ^ 5 := by
    intro s a b c x y hs ha hb hc hx hy hle
    have hnn : 0 ≤ s * (a ^ (8 / 5 : ℝ) * b ^ (2 / 5 : ℝ) * c ^ (2 / 5 : ℝ)) := by
      apply mul_nonneg hs
      apply mul_nonneg
      · exact mul_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
      · exact Real.rpow_nonneg hc _
    have h5 := Real.rpow_le_rpow hnn hle (show (0 : ℝ) ≤ ((5 : ℕ) : ℝ) by norm_num)
    simp only [Real.rpow_natCast] at h5
    have heq : (s * (a ^ (8 / 5 : ℝ) * b ^ (2 / 5 : ℝ) * c ^ (2 / 5 : ℝ))) ^ 5 =
        s ^ 5 * a ^ 8 * b ^ 2 * c ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, e8 a ha, e2 b hb, e2 c hc]
      ring
    rwa [heq] at h5
  have rpow_of_pow5 : ∀ (s a b c x y : ℝ), 0 ≤ s → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ x → 0 ≤ y →
      s * a ^ 8 * b ^ 2 * c ^ 2 ≤ (x * y) ^ 5 →
      s ^ (1 / 5 : ℝ) * (a ^ (8 / 5 : ℝ) * b ^ (2 / 5 : ℝ) * c ^ (2 / 5 : ℝ)) ≤ x * y := by
    intro s a b c x y hs ha hb hc hx hy hle
    have hnnL : 0 ≤ s * a ^ 8 * b ^ 2 * c ^ 2 := by
      apply mul_nonneg _ (pow_nonneg hc 2)
      apply mul_nonneg _ (pow_nonneg hb 2)
      exact mul_nonneg hs (pow_nonneg ha 8)
    have h := Real.rpow_le_rpow hnnL hle (show (0 : ℝ) ≤ (1 / 5 : ℝ) by norm_num)
    have heqL : (s * a ^ 8 * b ^ 2 * c ^ 2) ^ (1 / 5 : ℝ) =
        s ^ (1 / 5 : ℝ) * (a ^ (8 / 5 : ℝ) * b ^ (2 / 5 : ℝ) * c ^ (2 / 5 : ℝ)) := by
      have h1 : 0 ≤ s * a ^ 8 := mul_nonneg hs (pow_nonneg ha 8)
      have h2 : 0 ≤ s * a ^ 8 * b ^ 2 := mul_nonneg h1 (pow_nonneg hb 2)
      rw [Real.mul_rpow h2 (pow_nonneg hc 2), Real.mul_rpow h1 (pow_nonneg hb 2),
        Real.mul_rpow hs (pow_nonneg ha 8), f8 a ha, f2 b hb, f2 c hc]
      ring
    rw [heqL, f5 (x * y) (mul_nonneg hx hy)] at h
    exact h
  have hodd_of_gt : ∀ (p : ℕ), Nat.Prime p → 2 < p → Odd p := by
    intro p hp hp2
    exact hp.odd_of_ne_two (by omega)
  have hgt_of_odd : ∀ (p : ℕ), Nat.Prime p → Odd p → 2 < p := by
    intro p hp hodd
    obtain ⟨k, hk⟩ := hodd
    have h2le := hp.two_le
    omega
  have hcard_le_prime : ∀ (q : ℕ), Nat.Prime q → ∀ S : Finset (ZMod q), S.card ≤ q := by
    intro q hq S
    haveI : NeZero q := ⟨hq.pos.ne'⟩
    have h := Finset.card_le_univ S
    simpa [ZMod.card q] using h
  have hsum_eq : ∀ (q : ℕ) (A B : Finset (ZMod q)),
      Audit.A1748.sumImage A B = Audit.A1748s1.auxAdd A B := by
    intro q A B
    rfl
  have hprod_eq : ∀ (q : ℕ) (A C : Finset (ZMod q)),
      Audit.A1748.productImage A C = Audit.A1748s1.auxMul A C := by
    intro q A C
    rfl
  constructor
  · intro h1
    unfold Audit.A1748.claim_1 at h1
    obtain ⟨scale, hscale, threshold, hmain⟩ := h1
    unfold Audit.A1748s1.claim_1
    set M : ℝ := (threshold : ℝ) + 1 with hMdef
    have hMpos : 0 < M := by
      rw [hMdef]
      positivity
    have hcpos : 0 < min (scale ^ (1 / 5 : ℝ)) (M ^ (12 / 5 : ℝ))⁻¹ :=
      lt_min_iff.mpr ⟨Real.rpow_pos_of_pos hscale _,
        inv_pos.mpr (Real.rpow_pos_of_pos hMpos _)⟩
    refine ⟨min (scale ^ (1 / 5 : ℝ)) (M ^ (12 / 5 : ℝ))⁻¹, hcpos, ?_⟩
    intro p hp hodd A B C hAB hAC hAcard
    by_cases hA0 : A.card = 0
    · have hcast0 : (A.card : ℝ) = 0 := by simp [hA0]
      rw [hcast0, Real.zero_rpow (show (8 / 5 : ℝ) ≠ 0 by norm_num)]
      simp only [zero_mul, mul_zero]
      positivity
    · have hApos : 0 < A.card := Nat.pos_of_ne_zero hA0
      have hBpos : 0 < B.card := by omega
      have hCpos : 0 < C.card := by omega
      have hPnn : 0 ≤ (A.card : ℝ) ^ (8 / 5 : ℝ) * (B.card : ℝ) ^ (2 / 5 : ℝ) *
          (C.card : ℝ) ^ (2 / 5 : ℝ) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      by_cases hpthr : threshold ≤ p
      · have hgt2 : 2 < p := hgt_of_odd p hp hodd
        have hnatcond : A.card ^ 2 ≤ p := hsq_of_card A.card p hAcard
        have hineq := hmain p hp hgt2 hpthr A B C hAB hAC hnatcond
        rw [hsum_eq p A B, hprod_eq p A C] at hineq
        have hscaled := rpow_of_pow5 scale (A.card : ℝ) (B.card : ℝ) (C.card : ℝ)
          ((Audit.A1748s1.auxAdd A B).card : ℝ) ((Audit.A1748s1.auxMul A C).card : ℝ)
          hscale.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hineq
        exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hPnn) hscaled
      · have hplt : p < threshold := by omega
        have hAleM : (A.card : ℝ) ≤ M := by
          have hle : A.card ≤ p := hcard_le_prime p hp A
          have hnat : A.card ≤ threshold + 1 := by omega
          rw [hMdef]
          exact_mod_cast hnat
        have hBleM : (B.card : ℝ) ≤ M := by
          have hle : B.card ≤ p := hcard_le_prime p hp B
          have hnat : B.card ≤ threshold + 1 := by omega
          rw [hMdef]
          exact_mod_cast hnat
        have hCleM : (C.card : ℝ) ≤ M := by
          have hle : C.card ≤ p := hcard_le_prime p hp C
          have hnat : C.card ≤ threshold + 1 := by omega
          rw [hMdef]
          exact_mod_cast hnat
        have hPAle : (A.card : ℝ) ^ (8 / 5 : ℝ) ≤ M ^ (8 / 5 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hAleM (by norm_num)
        have hPBle : (B.card : ℝ) ^ (2 / 5 : ℝ) ≤ M ^ (2 / 5 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hBleM (by norm_num)
        have hPCle : (C.card : ℝ) ^ (2 / 5 : ℝ) ≤ M ^ (2 / 5 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hCleM (by norm_num)
        have hPle : (A.card : ℝ) ^ (8 / 5 : ℝ) * (B.card : ℝ) ^ (2 / 5 : ℝ) *
            (C.card : ℝ) ^ (2 / 5 : ℝ) ≤ M ^ (12 / 5 : ℝ) := by
          have h1 : (A.card : ℝ) ^ (8 / 5 : ℝ) * (B.card : ℝ) ^ (2 / 5 : ℝ) *
              (C.card : ℝ) ^ (2 / 5 : ℝ) ≤
              M ^ (8 / 5 : ℝ) * M ^ (2 / 5 : ℝ) * M ^ (2 / 5 : ℝ) :=
            mul_le_mul (mul_le_mul hPAle hPBle (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_nonneg hMpos.le _)) hPCle (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (mul_nonneg (Real.rpow_nonneg hMpos.le _) (Real.rpow_nonneg hMpos.le _))
          have h2eq : M ^ (8 / 5 : ℝ) * M ^ (2 / 5 : ℝ) * M ^ (2 / 5 : ℝ) =
              M ^ (12 / 5 : ℝ) := by
            have hexp : (12 / 5 : ℝ) = (8 / 5 : ℝ) + (2 / 5 : ℝ) + (2 / 5 : ℝ) := by norm_num
            rw [hexp, Real.rpow_add hMpos, Real.rpow_add hMpos]
          rwa [h2eq] at h1
        obtain ⟨a, ha⟩ := Finset.card_pos.mp hApos
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hBpos
        obtain ⟨d, hd⟩ := Finset.card_pos.mp hCpos
        have hsum1 : 1 ≤ (Audit.A1748s1.auxAdd A B).card := by
          apply Finset.card_pos.mpr
          refine ⟨a + b, ?_⟩
          unfold Audit.A1748s1.auxAdd
          exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
        have hprod1 : 1 ≤ (Audit.A1748s1.auxMul A C).card := by
          apply Finset.card_pos.mpr
          refine ⟨a * d, ?_⟩
          unfold Audit.A1748s1.auxMul
          exact Finset.mem_image.mpr ⟨(a, d), Finset.mem_product.mpr ⟨ha, hd⟩, rfl⟩
        have hsum1R : (1 : ℝ) ≤ ((Audit.A1748s1.auxAdd A B).card : ℝ) := by
          exact_mod_cast hsum1
        have hprod1R : (1 : ℝ) ≤ ((Audit.A1748s1.auxMul A C).card : ℝ) := by
          exact_mod_cast hprod1
        have hXY1 : (1 : ℝ) ≤ ((Audit.A1748s1.auxAdd A B).card : ℝ) *
            ((Audit.A1748s1.auxMul A C).card : ℝ) := by
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ ((Audit.A1748s1.auxAdd A B).card : ℝ) *
                ((Audit.A1748s1.auxMul A C).card : ℝ) :=
              mul_le_mul hsum1R hprod1R zero_le_one (by linarith)
        have hc_le : min (scale ^ (1 / 5 : ℝ)) (M ^ (12 / 5 : ℝ))⁻¹ ≤
            (M ^ (12 / 5 : ℝ))⁻¹ := min_le_right _ _
        have hMpowpos : 0 < M ^ (12 / 5 : ℝ) := Real.rpow_pos_of_pos hMpos _
        calc min (scale ^ (1 / 5 : ℝ)) (M ^ (12 / 5 : ℝ))⁻¹ *
              ((A.card : ℝ) ^ (8 / 5 : ℝ) * (B.card : ℝ) ^ (2 / 5 : ℝ) *
                (C.card : ℝ) ^ (2 / 5 : ℝ))
            ≤ (M ^ (12 / 5 : ℝ))⁻¹ * M ^ (12 / 5 : ℝ) :=
              mul_le_mul hc_le hPle hPnn (inv_nonneg.mpr hMpowpos.le)
          _ = 1 := by rw [inv_mul_cancel₀ hMpowpos.ne']
          _ ≤ ((Audit.A1748s1.auxAdd A B).card : ℝ) *
              ((Audit.A1748s1.auxMul A C).card : ℝ) := hXY1
  · intro h2
    unfold Audit.A1748s1.claim_1 at h2
    obtain ⟨c, hcpos, hmain⟩ := h2
    unfold Audit.A1748.claim_1
    refine ⟨c ^ 5, pow_pos hcpos 5, 0, ?_⟩
    intro p hp hpgt _hthr A B C hAB hAC hAcardNat
    have hodd : Odd p := hodd_of_gt p hp hpgt
    have hAcardReal : (A.card : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      hcard_of_sq A.card p hAcardNat
    have hineq := hmain p hp hodd A B C hAB hAC hAcardReal
    rw [← hsum_eq p A B, ← hprod_eq p A C] at hineq
    exact pow5_of_rpow c (A.card : ℝ) (B.card : ℝ) (C.card : ℝ)
      ((Audit.A1748.sumImage A B).card : ℝ) ((Audit.A1748.productImage A C).card : ℝ)
      hcpos.le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) hineq

end Sub.S1748s1
