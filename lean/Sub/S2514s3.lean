import Mathlib
import Audit.A2514
import Audit.A2514s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2514s3

theorem solution : Audit.A2514.claim_3 ↔ Audit.A2514s3.claim_1 := by
  have hneg1Z : ∀ n : ℕ, (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := fun n => by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, ih]
      by_cases hk : k % 2 = 0
      · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
        rw [if_pos hk, if_neg hk1]
        norm_num
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [if_neg hk, if_pos hk1]
        norm_num
  have hneg1R : ∀ n : ℕ, (-1 : ℝ) ^ n = if n % 2 = 0 then 1 else -1 := fun n => by
    induction n with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, ih]
      by_cases hk : k % 2 = 0
      · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
        rw [if_pos hk, if_neg hk1]
        norm_num
      · have hk1 : (k + 1) % 2 = 0 := by omega
        rw [if_neg hk, if_pos hk1]
        norm_num
  have hoffZ : ∀ n : ℕ, (1 + (-1 : ℤ) ^ n) / 2 = (Audit.A2514.offset n : ℤ) := fun n => by
    rw [hneg1Z n]
    simp only [Audit.A2514.offset]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, if_pos hn]
      norm_num
    · rw [if_neg hn, if_neg hn]
      norm_num
  have hoffNat : ∀ n : ℕ, ((1 + (-1 : ℤ) ^ n) / 2).toNat = Audit.A2514.offset n := fun n => by
    rw [hoffZ n]
    rfl
  have hoffR : ∀ n : ℕ, (1 + (-1 : ℝ) ^ n) / 2 = (Audit.A2514.offset n : ℝ) := fun n => by
    rw [hneg1R n]
    simp only [Audit.A2514.offset]
    by_cases hn : n % 2 = 0
    · rw [if_pos hn, if_pos hn]
      norm_num
    · rw [if_neg hn, if_neg hn]
      norm_num
  have h1moffR : ∀ n : ℕ, (1 - (-1 : ℝ) ^ n) / 2 = 1 - (Audit.A2514.offset n : ℝ) := fun n => by
    rw [← hoffR n]
    ring
  have hdiv2 : ∀ m : ℕ, (m : ℤ) / 2 = ((m / 2 : ℕ) : ℤ) := fun _ => rfl
  have hupper : ∀ n : ℕ, 1 ≤ n →
      (((n : ℤ) - 1 - (1 + (-1 : ℤ) ^ n) / 2) / 2).toNat =
        (n - 1 - Audit.A2514.offset n) / 2 := fun n hn => by
    rw [hoffZ n]
    have hge : 1 + Audit.A2514.offset n ≤ n := by
      simp only [Audit.A2514.offset]
      by_cases hp : n % 2 = 0
      · rw [if_pos hp]; omega
      · rw [if_neg hp]; omega
    have hsub : (n : ℤ) - 1 - (Audit.A2514.offset n : ℤ) =
        ((n - 1 - Audit.A2514.offset n : ℕ) : ℤ) := by omega
    rw [hsub, hdiv2 (n - 1 - Audit.A2514.offset n)]
    rfl
  have hcoeff : ∀ p q : ℕ, Audit.A2514.offset p ≤ q →
      Audit.A2514.coeffA p q = Audit.A2514s3.coeffA p q := fun p q hq => by
    simp only [Audit.A2514.coeffA, Audit.A2514s3.coeffA]
    rw [hoffZ p]
    have hsub : (q : ℤ) - (Audit.A2514.offset p : ℤ) =
        ((q - Audit.A2514.offset p : ℕ) : ℤ) := by omega
    rw [hsub, hdiv2 (q - Audit.A2514.offset p), zpow_natCast]
    have hset : Finset.range ((p - q - 1) / 2 + 1) = Finset.Icc 0 ((p - q - 1) / 2) := by
      ext l
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hset]
  have htanSum : ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ),
      Audit.A2514.trigSum n x
        (fun y => Real.sin (y + (1 - (Audit.A2514.offset n : ℝ)) * (Real.pi / 2))) 1 =
      (1 / 2 : ℝ) * (1 + (1 + (-1 : ℝ) ^ n) / 2) *
          Audit.A2514s3.coeffA n (((1 + (-1 : ℤ) ^ n) / 2).toNat) *
          Real.sin (((1 + (-1 : ℝ) ^ n) / 2) * x +
            ((1 - (-1 : ℝ) ^ n) / 2) * (Real.pi / 2)) +
        ∑ k ∈ Finset.Icc 1 (((n : ℤ) - 1 - (1 + (-1 : ℤ) ^ n) / 2) / 2).toNat,
          Audit.A2514s3.coeffA n (2 * k + ((1 + (-1 : ℤ) ^ n) / 2).toNat) *
            Real.sin ((2 * (k : ℝ) + (1 + (-1 : ℝ) ^ n) / 2) * x +
              ((1 - (-1 : ℝ) ^ n) / 2) * (Real.pi / 2)) := fun n hn x => by
    simp only [Audit.A2514.trigSum, Audit.A2514.harmonicTerm]
    rw [hoffNat n, hoffR n, h1moffR n, hupper n hn]
    rw [mul_zero, zero_add]
    rw [hcoeff n (Audit.A2514.offset n) (le_refl _)]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      rw [one_pow, one_mul, hcoeff n (2 * k + Audit.A2514.offset n) (Nat.le_add_left _ _)]
      push_cast
      rfl
  have hcotSum : ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ),
      Audit.A2514.trigSum n x Real.cos (-1) =
      (1 / 2 : ℝ) * (1 + (1 + (-1 : ℝ) ^ n) / 2) *
          Audit.A2514s3.coeffA n (((1 + (-1 : ℤ) ^ n) / 2).toNat) *
          Real.cos (((1 + (-1 : ℝ) ^ n) / 2) * x) +
        ∑ k ∈ Finset.Icc 1 (((n : ℤ) - 1 - (1 + (-1 : ℤ) ^ n) / 2) / 2).toNat,
          (-1 : ℝ) ^ k * Audit.A2514s3.coeffA n (2 * k + ((1 + (-1 : ℤ) ^ n) / 2).toNat) *
            Real.cos ((2 * (k : ℝ) + (1 + (-1 : ℝ) ^ n) / 2) * x) := fun n hn x => by
    simp only [Audit.A2514.trigSum, Audit.A2514.harmonicTerm]
    rw [hoffNat n, hoffR n, hupper n hn]
    rw [mul_zero, zero_add]
    rw [hcoeff n (Audit.A2514.offset n) (le_refl _)]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      rw [hcoeff n (2 * k + Audit.A2514.offset n) (Nat.le_add_left _ _), ← mul_assoc]
      push_cast
      rfl
  have hcotFun : Real.cot = fun t : ℝ => Real.cos t / Real.sin t := by
    funext t
    exact Real.cot_eq_cos_div_sin t
  constructor
  · intro h n hn
    constructor
    · intro x hx
      rw [(h n hn x).1 hx, htanSum n hn x]
    · intro x hx
      rw [← hcotFun, (h n hn x).2 hx, hcotSum n hn x]
  · intro h n hn x
    constructor
    · intro hx
      rw [(h n hn).1 x hx, ← htanSum n hn x]
    · intro hx
      rw [hcotFun, (h n hn).2 x hx, ← hcotSum n hn x]

end Sub.S2514s3
