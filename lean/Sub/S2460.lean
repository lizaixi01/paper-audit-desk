import Mathlib
import Audit.A2450

set_option autoImplicit false

namespace Sub.S2460

theorem solution : Audit.A2450.claim_12 := by
  intro p m f q beta hp hv hdec hm4 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq
  have hq2 : 2 <= q := hq.two_le
  have hp2 : 2 <= p := hp.two_le
  have hrevpos : 0 < Audit.A2450.revB 10 p := by omega
  have hqble : q ^ beta <= Audit.A2450.revB 10 p := Nat.le_of_dvd hrevpos hdvd
  have h2q : 2 ^ beta <= q ^ beta := Nat.pow_le_pow_left hq2 beta
  have hlen : (Nat.digits 10 p).reverse.length = m + 1 := by
    rw [List.length_reverse]
    simpa [Audit.A2450.decLen] using hdec
  have hdig : forall x, x ∈ (Nat.digits 10 p).reverse -> x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  have hrevlt : Audit.A2450.revB 10 p < 10 ^ (m + 1) := by
    show Nat.ofDigits 10 (Nat.digits 10 p).reverse < 10 ^ (m + 1)
    calc Nat.ofDigits 10 (Nat.digits 10 p).reverse
        < 10 ^ (Nat.digits 10 p).reverse.length :=
          Nat.ofDigits_lt_base_pow_length (by norm_num) hdig
      _ = 10 ^ (m + 1) := by rw [hlen]
  have hnat : 2 ^ beta <= 10 ^ (m + 1) - 1 := by
    have h1 : 1 <= 10 ^ (m + 1) := by
      have h0 : 0 < 10 ^ (m + 1) := pow_pos (by norm_num : (0 : ℕ) < 10) (m + 1)
      omega
    omega
  constructor
  . have h10pos : 1 <= 10 ^ (m + 1) := by
      have h0 : 0 < 10 ^ (m + 1) := pow_pos (by norm_num : (0 : ℕ) < 10) (m + 1)
      omega
    have hpos : 0 < (10 : ℝ) ^ (m + 1) - 1 := by
      have hbig : (1 : ℝ) < (10 : ℝ) ^ (m + 1) := by
        have hge : (10 : ℝ) ^ (1 : ℕ) <= (10 : ℝ) ^ (m + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega : 1 <= m + 1)
        have h2 : (10 : ℝ) ^ (1 : ℕ) = 10 := by norm_num
        rw [h2] at hge
        linarith
      linarith
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos]
    calc (2 : ℝ) ^ ((beta : ℝ)) = ((2 ^ beta : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, Nat.cast_pow]
          norm_num
      _ <= ((10 ^ (m + 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (10 : ℝ) ^ (m + 1) - 1 := by
          rw [Nat.cast_sub h10pos, Nat.cast_pow]
          norm_num
  . have hmR : (4 : ℝ) <= (m : ℝ) := by exact_mod_cast hm4
    have h9 := Audit.A2450.prove_claim_9 (m : ℝ) (by linarith)
    have h10 := Audit.A2450.prove_claim_10 m (by omega)
    have hmain : Real.logb 2 ((10 : ℝ) ^ ((m : ℝ) + 1) - 1) < (10 : ℝ) ^ ((m : ℝ) - 1) := by
      calc Real.logb 2 ((10 : ℝ) ^ ((m : ℝ) + 1) - 1) < ((m : ℝ) + 1) * Real.logb 2 10 := h9
        _ < (10 : ℝ) ^ ((m : ℝ) - 1) := h10
    have hexp1 : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hexp2 : (((m - 1 : ℕ)) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 <= m)]
      norm_num
    rw [← Real.rpow_natCast (10 : ℝ) (m + 1), ← Real.rpow_natCast (10 : ℝ) (m - 1), hexp1, hexp2]
    exact hmain

end Sub.S2460
