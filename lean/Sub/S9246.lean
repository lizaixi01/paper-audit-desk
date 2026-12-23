import Mathlib
import Audit.A8731

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9246

open Audit.A8731

theorem prove_claim_8 : Audit.A8731.claim_8 := by
  intro k hk c hc1 hc2
  set a : ℕ → ℝ := fun i => ((k - 1).choose i : ℝ) with ha
  set b : ℕ → ℝ := fun i => if i = 0 then 0 else ((k - 1).choose (i - 1) : ℝ) with hb
  set A : ℝ := ∑ i ∈ Finset.range (k + 1), a i ^ 2 * c ^ i with hA
  set M : ℝ := ∑ i ∈ Finset.range (k + 1), 2 * a i * b i * c ^ i with hM
  set S : ℝ := ∑ i ∈ Finset.range (k + 1), ((k.choose i : ℝ) ^ 2) * c ^ i with hS
  set T : ℝ := ∑ i ∈ Finset.range (k + 1),
    (1 - (i : ℝ) / (k : ℝ)) * ((k.choose i : ℝ) ^ 2) * c ^ i with hT
  have hc0 : (0 : ℝ) ≤ c := le_trans zero_le_one hc1
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i => Nat.cast_nonneg _
  have hb_nonneg : ∀ i, 0 ≤ b i := by
    intro i
    by_cases hi : i = 0 <;> simp [hb, hi]
  have hC : ∀ i, (k.choose i : ℝ) = a i + b i := by
    intro i
    cases i with
    | zero => simp [ha, hb]
    | succ i =>
      have hnat : k.choose (i + 1) = (k - 1).choose i + (k - 1).choose (i + 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Nat.choose_succ_succ]
      rw [hnat]
      push_cast
      simp [ha, hb]
      ring
  have hkey : ∀ i ∈ Finset.range (k + 1),
      (1 - (i : ℝ) / (k : ℝ)) * (k.choose i : ℝ) ^ 2 = a i * (k.choose i : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp hi
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hnat : (k - 1).choose i * k = k.choose i * (k - i) := by
      have h := Nat.choose_mul_succ_eq (k - 1) i
      rwa [show k - 1 + 1 = k by omega] at h
    have hcast : a i * (k : ℝ) = (k.choose i : ℝ) * ((k : ℝ) - i) := by
      have h2 : (((k - 1).choose i * k : ℕ) : ℝ)
          = ((k.choose i * (k - i) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub hik] at h2
      exact h2
    calc (1 - (i : ℝ) / (k : ℝ)) * (k.choose i : ℝ) ^ 2
        = ((k.choose i : ℝ) * ((k : ℝ) - i)) * (k.choose i : ℝ) / (k : ℝ) := by
          field_simp
      _ = (a i * (k : ℝ)) * (k.choose i : ℝ) / (k : ℝ) := by rw [← hcast]
      _ = a i * (k.choose i : ℝ) := by field_simp
  have hA_nonneg : 0 ≤ A :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg hc0 _)
  have hM_nonneg : 0 ≤ M :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (ha_nonneg i)) (hb_nonneg i))
        (pow_nonneg hc0 _)
  have hA_one : 1 ≤ A := by
    have h0 : a 0 ^ 2 * c ^ 0 ≤ A :=
      Finset.single_le_sum
        (fun i _ => mul_nonneg (sq_nonneg _) (pow_nonneg hc0 _))
        (Finset.mem_range.mpr (by omega))
    have ha0 : a 0 = 1 := by simp [ha]
    rw [ha0] at h0
    simpa using h0
  have hS_eq : S = (1 + c) * A + M := by
    have hterm : ∀ i, ((k.choose i : ℝ) ^ 2) * c ^ i
        = a i ^ 2 * c ^ i + b i ^ 2 * c ^ i + 2 * a i * b i * c ^ i := by
      intro i
      rw [hC i]
      ring
    have hsum : S = A + (∑ i ∈ Finset.range (k + 1), b i ^ 2 * c ^ i) + M := by
      rw [hS, hA, hM, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => hterm i
    have hbshift : (∑ i ∈ Finset.range (k + 1), b i ^ 2 * c ^ i) = c * A := by
      have hA' : A = ∑ i ∈ Finset.range k, a i ^ 2 * c ^ i := by
        rw [hA, Finset.sum_range_succ]
        have hak : a k = 0 := by
          show ((k - 1).choose k : ℝ) = 0
          rw [Nat.choose_eq_zero_of_lt (by omega)]
          norm_num
        rw [hak]
        simp
      rw [Finset.sum_range_succ', hA', Finset.mul_sum]
      have hb0 : b 0 = 0 := by simp [hb]
      simp only [hb0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro i _
      have hbi : b (i + 1) = a i := by simp [hb, ha]
      rw [hbi, pow_succ]
      ring
    rw [hsum, hbshift]
    ring
  have hT_eq : T = A + M / 2 := by
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (1 - (i : ℝ) / (k : ℝ)) * ((k.choose i : ℝ) ^ 2) * c ^ i
          = a i ^ 2 * c ^ i + (2 * a i * b i * c ^ i) / 2 := by
      intro i hi
      rw [hkey i hi, hC i]
      ring
    rw [hT, hA, hM, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have hS_pos : 0 < S := by
    rw [hS_eq]
    have h2 : (2 : ℝ) ≤ (1 + c) * A := by
      nlinarith [hA_one, hc1, hA_nonneg,
        mul_nonneg (show (0 : ℝ) ≤ c - 1 by linarith)
          (show (0 : ℝ) ≤ A - 1 by linarith)]
    linarith
  rw [ge_iff_le, le_div_iff₀ hS_pos, hT_eq, hS_eq]
  have hprod : 0 ≤ (2 - c) * A :=
    mul_nonneg (by linarith) hA_nonneg
  linarith

end Sub.S9246
