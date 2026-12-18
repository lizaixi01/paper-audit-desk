import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A6826

/-- Auxiliary definition: number of decimal digits, with value 0 at 0. -/
def decLen (n : ℕ) : ℕ := (Nat.digits 10 n).length

/-- Auxiliary definition: reverse the base b digits of n. -/
def revB (b n : ℕ) : ℕ := Nat.ofDigits b (Nat.digits b n).reverse

/-- Auxiliary definition: the additive function v, summed over prime factors. -/
def vFun (n : ℕ) : ℕ :=
  ∑ p ∈ n.factorization.support,
    (p + if 1 < n.factorization p then n.factorization p else 0)

/-- Auxiliary predicate: v-palindrome in base b in the sense of Definition 1.4. -/
def isVP (b n : ℕ) : Prop :=
  2 ≤ b ∧ 1 ≤ n ∧ ¬ b ∣ n ∧ n ≠ revB b n ∧ vFun n = vFun (revB b n)

/-- Lemma 3.2 under the paper's standing setup, which is restated inside the claim:
p is a prime v-palindrome in base 10 with m+1 decimal digits, m >= 4, p lies in the
range 10^m + 3 <= p <= 10^(m+1) - 3 printed in (3.1), r(p) = revB 10 p > p is composite,
r(p) = f * q^beta with q the largest prime factor of r(p) and q^beta the highest power
of q dividing r(p). Conclusion: beta <= log_2(10^(m+1) - 1) and
log_2(10^(m+1) - 1) < 10^(m-1), with beta read as a real number. -/
def claim_12 : Prop :=
  ∀ (p m f q β : ℕ), Nat.Prime p → isVP 10 p → decLen p = m + 1 → 4 ≤ m →
    10 ^ m + 3 ≤ p → p ≤ 10 ^ (m + 1) - 3 →
    p < revB 10 p → ¬ Nat.Prime (revB 10 p) → revB 10 p = f * q ^ β →
    Nat.Prime q → 1 ≤ β → q ^ β ∣ revB 10 p → ¬ (q ^ (β + 1) ∣ revB 10 p) →
    (∀ s : ℕ, Nat.Prime s → s ∣ revB 10 p → s ≤ q) →
    (β : ℝ) ≤ Real.logb 2 ((10 : ℝ) ^ (m + 1) - 1) ∧
    Real.logb 2 ((10 : ℝ) ^ (m + 1) - 1) < (10 : ℝ) ^ (m - 1)

/-- Lemma 2.8(a), the logarithmic bound used below. -/
theorem helper_28a : ∀ x : ℝ, -1 < x →
    Real.logb 2 ((10 : ℝ) ^ (x + 1) - 1) < (x + 1) * Real.logb 2 10 := by
  intro x hx
  have hx1 : 0 < x + 1 := by linarith
  have h10 : (1 : ℝ) < (10 : ℝ) ^ (x + 1) := Real.one_lt_rpow (by norm_num) hx1
  have hpos : 0 < (10 : ℝ) ^ (x + 1) - 1 := by linarith
  have hlt : (10 : ℝ) ^ (x + 1) - 1 < (10 : ℝ) ^ (x + 1) := by linarith
  have step1 : Real.logb 2 ((10 : ℝ) ^ (x + 1) - 1) < Real.logb 2 ((10 : ℝ) ^ (x + 1)) :=
    Real.logb_lt_logb (by norm_num) hpos hlt
  have step2 : Real.logb 2 ((10 : ℝ) ^ (x + 1)) = (x + 1) * Real.logb 2 10 :=
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)
  rw [step2] at step1
  exact step1

/-- Lemma 2.8(b), the power bound for the logarithm of 10 used below. -/
theorem helper_28b : ∀ n : ℕ, 2 ≤ n →
    ((n : ℝ) + 1) * Real.logb 2 10 < (10 : ℝ) ^ ((n : ℝ) - 1) := by
  have h10lt : (10 : ℝ) < (2 : ℝ) ^ ((10 : ℝ) / 3) := by
    have hcube : ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 = 1024 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((10 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (10 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    have hypos : 0 ≤ (2 : ℝ) ^ ((10 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    by_contra hle
    push_neg at hle
    have hle3 : ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 ≤ (10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hypos hle 3
    rw [hcube] at hle3
    norm_num at hle3
  have hlog : Real.logb 2 10 < 10 / 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    exact h10lt
  have hnat : ∀ n : ℕ, 2 ≤ n → 10 * (n + 1) ≤ 3 * 10 ^ (n - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h1 : n + 1 - 1 = n := by omega
      rw [h1]
      have hpowstep : (10 : ℕ) ^ n = 10 ^ (n - 1) * 10 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]
      rw [hpowstep]
      have hge1 : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
  intro n hn
  have hcast : (10 : ℝ) * ((n : ℝ) + 1) ≤ 3 * (10 : ℝ) ^ (n - 1) := by
    have h := hnat n hn
    have h' : ((10 * (n + 1) : ℕ) : ℝ) ≤ ((3 * 10 ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hexp : ((n : ℝ) - 1) = (((n - 1 : ℕ)) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc ((n : ℝ) + 1) * Real.logb 2 10
      < ((n : ℝ) + 1) * (10 / 3) := by
        apply mul_lt_mul_of_pos_left hlog
        positivity
    _ ≤ (10 : ℝ) ^ ((n : ℝ) - 1) := by
        rw [hexp, Real.rpow_natCast]
        linarith [hcast]

theorem prove_claim_12 : claim_12 := by
  intro p m f q beta hp hv hdec hm4 hrange1 hrange2 hplt hcomp hfac hq hb1 hdvd hmaxdvd hmaxq
  have hq2 : 2 <= q := hq.two_le
  have hp2 : 2 <= p := hp.two_le
  have hrevpos : 0 < revB 10 p := by omega
  have hqble : q ^ beta <= revB 10 p := Nat.le_of_dvd hrevpos hdvd
  have h2q : 2 ^ beta <= q ^ beta := Nat.pow_le_pow_left hq2 beta
  have hlen : (Nat.digits 10 p).reverse.length = m + 1 := by
    rw [List.length_reverse]
    simpa [decLen] using hdec
  have hdig : forall x, x ∈ (Nat.digits 10 p).reverse -> x < 10 := by
    intro x hx
    exact Nat.digits_lt_base (by norm_num) (List.mem_reverse.mp hx)
  have hrevlt : revB 10 p < 10 ^ (m + 1) := by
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
    have h9 := helper_28a (m : ℝ) (by linarith)
    have h10 := helper_28b m (by omega)
    have hmain : Real.logb 2 ((10 : ℝ) ^ ((m : ℝ) + 1) - 1) < (10 : ℝ) ^ ((m : ℝ) - 1) := by
      calc Real.logb 2 ((10 : ℝ) ^ ((m : ℝ) + 1) - 1) < ((m : ℝ) + 1) * Real.logb 2 10 := h9
        _ < (10 : ℝ) ^ ((m : ℝ) - 1) := h10
    have hexp1 : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hexp2 : (((m - 1 : ℕ)) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 <= m)]
      norm_num
    rw [← Real.rpow_natCast (10 : ℝ) (m + 1), ← Real.rpow_natCast (10 : ℝ) (m - 1), hexp1, hexp2]
    exact hmain

end Audit.A6826
