import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A11359

open Finset

-- Formula (2.1), also used over field extensions of the residue field.
noncomputable def sunLegendre {K : Type*} [Field K] (n : ℕ) (x : K) : K :=
  ∑ k ∈ range (n + 1),
    (n.choose k : K) * ((n + k).choose k : K) * ((x - 1) / 2) ^ k

-- Formula (1.5), with each monomial divided by the n-th power of the root.
noncomputable def sunNormalized {p : ℕ} [Fact p.Prime] (n : ℕ) (t : ZMod p) : ZMod p :=
  ((2 : ZMod p) ^ n)⁻¹ * ∑ k ∈ range (n / 2 + 1),
    (n.choose k : ZMod p) * ((2 * n - 2 * k).choose n : ZMod p) *
      (-1) ^ k * (t⁻¹) ^ k

noncomputable def sunSeries {p : ℕ} [Fact p.Prime] (z : ZMod p) : ZMod p :=
  ∑ k ∈ range (p / 4 + 1),
    ((4 * k).choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) * z ^ k

noncomputable def sunChi {p : ℕ} [Fact p.Prime] (x : ZMod p) : ZMod p :=
  (quadraticChar (ZMod p) x : ZMod p)

noncomputable def sunCubicI {p : ℕ} [Fact p.Prime] (t x : ZMod p) : ZMod p :=
  t * x ^ 3 - 3 * (t + 3) * x + 2 * (t - 9)

noncomputable def sunCubicII {p : ℕ} [Fact p.Prime] (t x : ZMod p) : ZMod p :=
  x ^ 3 - 3 * (3 * t + 5) / 2 * x + 9 * t + 7

def claim_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 < p → ∀ t : ZMod p,
    (t ≠ 0 →
      sunNormalized ((p - 1) / 2) t = sunLegendre (p / 4) ((2 - t) / t) ∧
      sunLegendre (p / 4) ((2 - t) / t) = sunSeries ((t - 1) / (64 * t)) ∧
      sunSeries ((t - 1) / (64 * t)) = (-1) ^ (p / 4) * sunSeries (1 / (64 * t)) ∧
      (-1) ^ (p / 4) * sunSeries (1 / (64 * t)) =
        -sunChi (-6 * t) * ∑ x : ZMod p, sunChi (sunCubicI t x)) ∧
    (sunLegendre (p / 4) t = sunSeries ((1 - t) / 128) ∧
      sunSeries ((1 - t) / 128) =
        -sunChi (6 : ZMod p) * ∑ x : ZMod p, sunChi (sunCubicII t x))

lemma sunOdd {p : ℕ} [hp : Fact p.Prime] (h : 3 < p) : p % 2 = 1 :=
  (Nat.Prime.mod_two_eq_one_iff_ne_two hp.out).mpr (by omega)

lemma sunDoubleHalf {p : ℕ} [Fact p.Prime] (h : 3 < p) : 2 * (p / 2) = p - 1 := by
  have := sunOdd h
  omega

lemma sunCastNe {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : 0 < i) (hip : i < p) :
    (i : ZMod p) ≠ 0 :=
  fun he => (Nat.not_le_of_lt hip) (Nat.le_of_dvd hi ((ZMod.natCast_eq_zero_iff i p).mp he))

lemma sunTwo {p : ℕ} [Fact p.Prime] (h : 3 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using sunCastNe (p := p) (i := 2) (by decide) (by omega)

lemma sunThree {p : ℕ} [Fact p.Prime] (h : 3 < p) : (3 : ZMod p) ≠ 0 := by
  simpa using sunCastNe (p := p) (i := 3) (by decide) h

lemma sunSix {p : ℕ} [Fact p.Prime] (h : 3 < p) : (6 : ZMod p) ≠ 0 := by
  rw [show (6 : ZMod p) = 2 * 3 by ring]
  exact mul_ne_zero (sunTwo h) (sunThree h)

lemma sunCharNeTwo {p : ℕ} [Fact p.Prime] (h : 3 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]
  omega

lemma sunEuler {p : ℕ} [Fact p.Prime] (h : 3 < p) (x : ZMod p) :
    sunChi x = x ^ (p / 2) := by
  rw [sunChi, quadraticChar_eq_pow_of_char_ne_two' (sunCharNeTwo h), ZMod.card]

-- In every extension containing a square root s, this is s^(-n) P_n(s)
-- as expanded in (1.5). The result is independent of the choice of s.
lemma sunNormalized_as_root {p : ℕ} [Fact p.Prime] {K : Type*} [Field K]
    (f : ZMod p →+* K) (n : ℕ) (t : ZMod p) (ht : t ≠ 0) (s : K) (hs : s ^ 2 = f t) :
    f (sunNormalized n t) =
      (s ^ n)⁻¹ * (((2 : K) ^ n)⁻¹ * ∑ k ∈ range (n / 2 + 1),
        (n.choose k : K) * ((2 * n - 2 * k).choose n : K) *
          (-1) ^ k * s ^ (n - 2 * k)) := by
  have hs0 : s ≠ 0 := by
    intro hz
    apply ht
    apply f.injective
    rw [← hs, hz, map_zero]
    ring
  rw [sunNormalized, map_mul, map_inv₀, map_pow, map_ofNat, map_sum,
    mul_left_comm (s ^ n)⁻¹]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : 2 * k ≤ n := by
    have := mem_range.mp hk
    omega
  have hsPow : ((f t)⁻¹) ^ k = (s ^ n)⁻¹ * s ^ (n - 2 * k) := by
    have hd : s ^ n = s ^ (n - 2 * k) * s ^ (2 * k) := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [← hs, inv_pow, ← pow_mul, hd, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hs0), mul_one]
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_inv₀, hsPow]
  ring

lemma sunShifted {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ZMod p) :
    sunLegendre n x =
      Polynomial.aeval ((1 - x) / 2) (Polynomial.shiftedLegendre n) := by
  rw [sunLegendre, Polynomial.shiftedLegendre, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Nat.choose_symm_add (a := n) (b := k),
    show (x - 1) / 2 = (-1) * ((1 - x) / 2) by ring, mul_pow]
  simp only [map_mul, map_pow, map_natCast, map_neg, map_one]
  ring

lemma sunParity {p : ℕ} [Fact p.Prime] (h : 3 < p) (n : ℕ) (x : ZMod p) :
    sunLegendre n x = (-1) ^ n * sunLegendre n (-x) := by
  rw [sunShifted, sunShifted, Polynomial.shiftedLegendre_eval_symm]
  have he : 1 - (1 - x) / 2 = (1 - -x) / 2 := by
    have h2 := sunTwo h
    field_simp
    ring
  rw [he]

lemma sun128 {p : ℕ} [Fact p.Prime] (h : 3 < p) : (128 : ZMod p) ≠ 0 := by
  rw [show (128 : ZMod p) = 2 ^ 7 by ring]
  exact pow_ne_zero _ (sunTwo h)

lemma sun64 {p : ℕ} [Fact p.Prime] (h : 3 < p) : (64 : ZMod p) ≠ 0 := by
  rw [show (64 : ZMod p) = 2 ^ 6 by ring]
  exact pow_ne_zero _ (sunTwo h)

-- Two ways to compute the n-th coefficient give formulas (2.1) and (1.5).
open Polynomial in
lemma sunCoeffShifted {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (n : ℕ) (s : K) :
    sunLegendre n s = ((2 : K) ^ n)⁻¹ * (((X + C s) ^ 2 - 1) ^ n).coeff n := by
  have hf : (X + C s) ^ 2 - 1 = (X + C (s - 1)) * ((X + C (s - 1)) + C 2) := by
    rw [map_sub, map_one, map_ofNat]
    ring
  rw [hf, mul_pow, add_pow (X + C (s - 1)) (C 2), Finset.mul_sum, finsetSum_coeff,
    sunLegendre, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hd : (2 : K) ^ (n - k) = 2 ^ n / 2 ^ k := by
    rw [eq_div_iff (pow_ne_zero _ h2), ← pow_add, Nat.sub_add_cancel hkn]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← map_pow, coeff_mul_natCast, coeff_mul_C,
    coeff_X_add_C_pow, Nat.add_sub_cancel_left, Nat.choose_symm_add (a := n) (b := k),
    div_pow, hd]
  field_simp

open Polynomial in
lemma sunCoeffOriginal {K : Type*} [Field K] (n : ℕ) (s : K) :
    (((X + C s) ^ 2 - 1) ^ n).coeff n =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose k : K) * ((2 * n - 2 * k).choose n : K) *
          (-1) ^ k * s ^ (n - 2 * k) := by
  have hf : (X + C s) ^ 2 - 1 = C (-1 : K) + (X + C s) ^ 2 := by
    rw [map_neg, map_one]
    ring
  rw [hf, add_pow, finsetSum_coeff]
  calc
    _ = ∑ k ∈ range (n + 1), (n.choose k : K) * ((2 * n - 2 * k).choose n : K) *
          (-1) ^ k * s ^ (n - 2 * k) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [coeff_mul_natCast, ← map_pow, coeff_C_mul, ← pow_mul, Nat.mul_sub_left_distrib,
        coeff_X_add_C_pow, show 2 * n - 2 * k - n = n - 2 * k by omega]
      ring
    _ = _ := by
      symm
      refine Finset.sum_subset (range_mono (by omega)) ?_
      intro k hkn hk
      rw [mem_range] at hkn hk
      rw [Nat.choose_eq_zero_of_lt (by omega : 2 * n - 2 * k < n), Nat.cast_zero,
        mul_zero, zero_mul, zero_mul]

lemma sunRootMeaning {p : ℕ} [Fact p.Prime] (h : 3 < p) {K : Type*} [Field K]
    (f : ZMod p →+* K) (n : ℕ) (t : ZMod p) (ht : t ≠ 0) (s : K) (hs : s ^ 2 = f t) :
    f (sunNormalized n t) = (s ^ n)⁻¹ * sunLegendre n s := by
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    apply sunTwo h
    apply f.injective
    rw [map_ofNat, map_zero, hz]
  rw [sunNormalized_as_root f n t ht s hs, sunCoeffShifted h2 n s, sunCoeffOriginal]

private lemma sunCoeffHalf {p : ℕ} [Fact p.Prime] (h : 3 < p) :
    2 * ((p / 2 : ℕ) : ZMod p) = -1 := by
  have hs : 2 * (p / 2) + 1 = p := by
    have := sunDoubleHalf h
    omega
  have he := congrArg (Nat.cast : ℕ → ZMod p) hs
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self] at he
  exact eq_neg_of_add_eq_zero_left he

lemma sunCentral {p : ℕ} [Fact p.Prime] (h : 3 < p) (j : ℕ) (hj : j ≤ p / 2) :
    ((2 * j).choose j : ZMod p) = (-4 : ZMod p) ^ j * ((p / 2).choose j : ZMod p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hc := congrArg (Nat.cast : ℕ → ZMod p) (Nat.succ_mul_centralBinom_succ j)
    simp only [Nat.centralBinom, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hc
    have hd := congrArg (Nat.cast : ℕ → ZMod p) (Nat.choose_succ_right_eq (p / 2) j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show j ≤ p / 2 by omega),
      Nat.cast_add, Nat.cast_one] at hd
    have he : 2 * (2 * (j : ZMod p) + 1) = -4 * (((p / 2 : ℕ) : ZMod p) - j) := by
      linear_combination 2 * sunCoeffHalf h
    apply mul_left_cancel₀ (sunCastNe (p := p) (i := j + 1) (by omega) (by omega))
    rw [Nat.cast_add, Nat.cast_one, hc, ih (by omega), he, pow_succ]
    calc
      _ = (-4 : ZMod p) ^ j * (-4) *
          (((p / 2).choose j : ZMod p) * (((p / 2 : ℕ) : ZMod p) - j)) := by ring
      _ = _ := by rw [← hd]; ring

-- The two possible parities of the half-index yield the same pair of factors.
private lemma sunCoeffPair {p : ℕ} [Fact p.Prime] (h : 3 < p) (k : ℕ) :
    (-4 : ZMod p) * (((p / 4 : ℕ) : ZMod p) + k + 1) * (((p / 4 : ℕ) : ZMod p) - k) =
      (((p / 2 : ℕ) : ZMod p) - (2 * k + 1)) * (((p / 2 : ℕ) : ZMod p) - 2 * k) := by
  have hh := sunCoeffHalf h
  rcases (show p / 2 = 2 * (p / 4) ∨ p / 2 = 2 * (p / 4) + 1 by omega) with hq | hq <;>
    simp only [hq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hh ⊢ <;>
    linear_combination -(2 * ((p / 4 : ℕ) : ZMod p) - 2 * k) * hh

private lemma sunCoeffDesc {p : ℕ} [Fact p.Prime] (h : 3 < p) (k : ℕ) (hk : k ≤ p / 4) :
    (-4 : ZMod p) ^ k * ((p / 4 + k).descFactorial (2 * k) : ZMod p) =
      ((p / 2).descFactorial (2 * k) : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      show p / 4 + (k + 1) = p / 4 + k + 1 by omega,
      Nat.succ_descFactorial_succ (p / 4 + k) (2 * k + 1),
      Nat.descFactorial_succ (p / 4 + k) (2 * k),
      Nat.descFactorial_succ (p / 2) (2 * k + 1), Nat.descFactorial_succ (p / 2) (2 * k),
      show p / 4 + k - 2 * k = p / 4 - k by omega]
    simp only [Nat.cast_mul, Nat.cast_sub (show k ≤ p / 4 by omega),
      Nat.cast_sub (show 2 * k + 1 ≤ p / 2 by omega),
      Nat.cast_sub (show 2 * k ≤ p / 2 by omega), Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    rw [← ih (by omega)]
    calc
      _ = (-4 : ZMod p) * (((p / 4 : ℕ) : ZMod p) + k + 1) * (((p / 4 : ℕ) : ZMod p) - k) *
          ((-4 : ZMod p) ^ k * ((p / 4 + k).descFactorial (2 * k) : ZMod p)) := by ring
      _ = _ := by rw [sunCoeffPair h k]; ring

lemma sunQuarter {p : ℕ} [hp : Fact p.Prime] (h : 3 < p) (k : ℕ) (hk : k ≤ p / 4) :
    ((p / 4).choose k : ZMod p) * ((p / 4 + k).choose k : ZMod p) =
      ((p / 2).choose k : ZMod p) * ((p / 2).choose (2 * k) : ZMod p) := by
  have hf : ((2 * k).factorial : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial, not_le]
    omega
  have he : (-4 : ZMod p) ^ k * ((p / 4 + k).choose (2 * k) : ZMod p) =
      ((p / 2).choose (2 * k) : ZMod p) := by
    have hd := sunCoeffDesc h k hk
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul] at hd
    apply mul_left_cancel₀ hf
    rw [mul_left_comm, hd]
  have hm := Nat.choose_mul (n := p / 4 + k) (k := 2 * k) (s := k) (by omega)
  rw [Nat.add_sub_cancel, show 2 * k - k = k by omega] at hm
  have hc := congrArg (Nat.cast : ℕ → ZMod p) hm
  simp only [Nat.cast_mul] at hc
  rw [mul_comm, ← hc, sunCentral h k (by omega), ← mul_assoc, mul_comm _ ((-4 : ZMod p) ^ k),
    he, mul_comm]

-- In the degree range of the expanded cubic, only degree p - 1 survives.
lemma sunTracePower {p : ℕ} [Fact p.Prime] {e : ℕ}
    (he : e ≠ 0) (hlt : e < 2 * (p - 1)) :
    (∑ u : ZMod p, u ^ e) = if e = p - 1 then -1 else 0 := by
  have hd : p - 1 ∣ e ↔ e = p - 1 :=
    ⟨fun h => Nat.eq_of_dvd_of_lt_two_mul he h hlt, fun h => h.symm ▸ dvd_refl _⟩
  calc
    _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e := by
      symm
      refine Fintype.sum_of_injective (fun u : (ZMod p)ˣ => (u : ZMod p))
        Units.val_injective _ _ ?_ (fun _ => rfl)
      intro x hx
      have hx0 : x = 0 := by
        by_contra hne
        exact hx ⟨Units.mk0 x hne, rfl⟩
      exact hx0.symm ▸ zero_pow he
    _ = _ := by
      rw [FiniteField.sum_pow_units, ZMod.card]
      simp only [hd]

-- For a fixed power k of the constant term, the inner index must equal k.
lemma sunTraceInner {p : ℕ} [Fact p.Prime] (h : 3 < p) (k : ℕ) (hk : k ≤ p / 2) :
    (∑ u : ZMod p, u ^ (p / 2) * (u * (u + 6)) ^ (p / 2 - k)) =
      -(((p / 2 - k).choose k : ZMod p) * 6 ^ (p / 2 - 2 * k)) := by
  let n := p / 2
  have hn : 2 * n = p - 1 := sunDoubleHalf h
  calc
    _ = ∑ u : ZMod p, ∑ j ∈ range (n - k + 1),
          u ^ (n + (n - k) + j) * (((n - k).choose j : ZMod p) * 6 ^ (n - k - j)) := by
      refine sum_congr rfl fun u _ => ?_
      rw [mul_pow, add_pow, mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [pow_add, pow_add]
      dsimp only [n]
      ring
    _ = ∑ j ∈ range (n - k + 1), (∑ u : ZMod p, u ^ (n + (n - k) + j)) *
          (((n - k).choose j : ZMod p) * 6 ^ (n - k - j)) := by
      rw [sum_comm]
      simp_rw [sum_mul]
    _ = _ := by
      rw [sum_eq_single k]
      · rw [show n + (n - k) + k = p - 1 by omega,
          sunTracePower (by omega) (by omega), ite_eq_left rfl,
          show n - k - k = p / 2 - 2 * k by omega, neg_one_mul]
      · intro j hj hne
        rw [mem_range] at hj
        rw [sunTracePower (by omega) (by omega), ite_eq_right (by omega), zero_mul]
      · intro hnot
        rw [mem_range] at hnot
        rw [Nat.choose_eq_zero_of_lt (by omega : n - k < k), Nat.cast_zero, zero_mul, mul_zero]

lemma sunPowerTrace {p : ℕ} [Fact p.Prime] (h : 3 < p) (c : ZMod p) :
    (∑ u : ZMod p, (u * (c + u * (u + 6))) ^ (p / 2)) =
      -(∑ k ∈ range (p / 4 + 1), ((p / 2).choose (2 * k) : ZMod p) *
        ((2 * k).choose k : ZMod p) * c ^ k * 6 ^ (p / 2 - 2 * k)) := by
  let n := p / 2
  calc
    _ = ∑ u : ZMod p, ∑ k ∈ range (n + 1),
          (u ^ n * (u * (u + 6)) ^ (n - k)) * ((n.choose k : ZMod p) * c ^ k) := by
      refine sum_congr rfl fun u _ => ?_
      rw [mul_pow, add_pow, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      dsimp only [n]
      ring
    _ = -(∑ k ∈ range (n + 1), (n.choose (2 * k) : ZMod p) *
          ((2 * k).choose k : ZMod p) * c ^ k * 6 ^ (n - 2 * k)) := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hc : (n.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) =
          (n.choose k : ZMod p) * ((n - k).choose k : ZMod p) := by
        rw [← Nat.cast_mul, Nat.choose_mul (by omega : k ≤ 2 * k),
          show 2 * k - k = k by omega, Nat.cast_mul]
      rw [← sum_mul, sunTraceInner h k (by omega), hc, neg_mul]
      congr 1
      dsimp only [n]
      ac_rfl
    _ = _ := by
      congr 1
      symm
      refine sum_subset (range_mono (by omega)) ?_
      intro k _ hnot
      rw [mem_range] at hnot
      rw [Nat.choose_eq_zero_of_lt (by omega : p / 2 < 2 * k), Nat.cast_zero,
        zero_mul, zero_mul, zero_mul]

-- Divide the expansion (1.5) termwise by the n-th power of the root.
lemma sunRootSeries {p : ℕ} [hp : Fact p.Prime] (h : 3 < p) (t : ZMod p) (ht : t ≠ 0) :
    sunNormalized (p / 2) t = (-1) ^ (p / 4) * sunSeries (1 / (64 * t)) := by
  -- Pascal's identity in row p gives the alternating signs in row p - 1.
  have hpred (j : ℕ) (hj : j < p) :
      ((p - 1).choose j : ZMod p) = (-1) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hz : (p.choose (j + 1) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (hp.out.dvd_choose_self (by omega) hj)
      rw [Nat.choose_succ_right p j hp.out.pos, Nat.cast_add, ih (by omega)] at hz
      rw [pow_succ]
      linear_combination hz

  -- Choose 2k elements of a half set first, then its remaining elements.
  -- At the even index 2k the sign from row p - 1 is positive.
  have hshift (k : ℕ) (hk : 2 * k ≤ p / 2) :
      ((2 * (p / 2) - 2 * k).choose (p / 2) : ZMod p) =
        (-1) ^ (p / 2) * ((p / 2).choose (2 * k) : ZMod p) := by
    have hm := Nat.choose_mul (n := 2 * (p / 2)) hk
    rw [Nat.choose_symm_of_eq_add (n := 2 * (p / 2) - 2 * k)
      (a := p / 2 - 2 * k) (b := p / 2) (by omega)] at hm
    have hc := congrArg (fun m : ℕ => (m : ZMod p)) hm
    simp only [Nat.cast_mul] at hc
    rw [sunDoubleHalf h, hpred (p / 2) (by omega), hpred (2 * k) (by omega),
      pow_mul, neg_one_sq, one_pow, one_mul] at hc
    rw [sunDoubleHalf h]
    exact hc.symm

  have hsign :
      ((2 : ZMod p) ^ (p / 2))⁻¹ * (-1) ^ (p / 2) = (-1) ^ (p / 4) := by
    have hi : ((2 : ZMod p) ^ (p / 2))⁻¹ = 2 ^ (p / 2) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, ← two_mul, sunDoubleHalf h, ZMod.pow_card_sub_one_eq_one (sunTwo h)]
    have ho := sunOdd h
    rw [hi, ← mul_pow, mul_neg_one, ← sunEuler h, sunChi,
      quadraticChar_neg_two (sunCharNeTwo h), ZMod.card, ZMod.χ₈'_nat_eq_if_mod_eight,
      ite_eq_right (by omega)]
    by_cases he : p % 8 = 1 ∨ p % 8 = 3
    · have hev : Even (p / 4) := Nat.even_iff.mpr (by omega)
      rw [ite_eq_left he, hev.neg_one_pow, Int.cast_one]
    · have hod : Odd (p / 4) := Nat.odd_iff.mpr (by omega)
      rw [ite_eq_right he, hod.neg_one_pow, Int.cast_neg, Int.cast_one]

  rw [sunNormalized, sunSeries, show p / 2 / 2 = p / 4 by omega, mul_sum, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk₂ : 2 * k ≤ p / 2 := by
    have := mem_range.mp hk
    omega
  rw [hshift k hk₂, show 4 * k = 2 * (2 * k) by omega,
    sunCentral h (2 * k) hk₂, sunCentral h k (by omega)]
  have hpows : (-4 : ZMod p) ^ (2 * k) * (-4) ^ k * (1 / (64 * t)) ^ k =
      (-1) ^ k * (t⁻¹) ^ k := by
    rw [pow_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    have h64 : (64 : ZMod p) ≠ 0 := by
      rw [show (64 : ZMod p) = 2 ^ 6 by ring]
      exact pow_ne_zero _ (sunTwo h)
    congr 1
    field_simp
    ring
  calc
    _ = (((2 : ZMod p) ^ (p / 2))⁻¹ * (-1) ^ (p / 2)) *
        ((p / 2).choose (2 * k) : ZMod p) * ((p / 2).choose k : ZMod p) *
        ((-1) ^ k * (t⁻¹) ^ k) := by ring
    _ = _ := by rw [hsign, ← hpows]; ring

lemma sunLegendreSeries {p : ℕ} [Fact p.Prime] (h : 3 < p) (t : ZMod p) :
    sunLegendre (p / 4) t = sunSeries ((1 - t) / 128) := by
  unfold sunLegendre sunSeries
  apply Finset.sum_congr rfl
  intro k hk
  have hkq : k ≤ p / 4 := Nat.le_of_lt_succ (mem_range.mp hk)
  have hkn : 2 * k ≤ p / 2 := by omega
  have ha : (t - 1) / 2 = (-4 : ZMod p) ^ 2 * (-4) * ((1 - t) / 128) := by
    field_simp [sunTwo h, sun128 h]
    ring
  rw [sunQuarter h k hkq, show 4 * k = 2 * (2 * k) by omega,
    sunCentral h (2 * k) hkn, sunCentral h k (by omega),
    pow_mul (-4 : ZMod p) 2 k, ha, mul_pow, mul_pow]
  ring

lemma sunShiftTrace {p : ℕ} [Fact p.Prime] (h : 3 < p) (t : ZMod p) :
    (∑ x : ZMod p, sunChi (sunCubicII t x)) =
      ∑ u : ZMod p, (u * (9 * (1 - t) / 2 + u * (u + 6))) ^ (p / 2) := by
  symm
  refine Fintype.sum_equiv (Equiv.addRight (2 : ZMod p)) _ _ ?_
  intro u
  rw [sunEuler h, show (Equiv.addRight (2 : ZMod p)) u = u + 2 from rfl, sunCubicII]
  congr 1
  field_simp [sunTwo h]
  ring

lemma sunSeriesTrace {p : ℕ} [Fact p.Prime] (h : 3 < p) (t : ZMod p) :
    sunSeries ((1 - t) / 128) =
      -sunChi (6 : ZMod p) * ∑ x : ZMod p, sunChi (sunCubicII t x) := by
  rw [sunShiftTrace h, sunPowerTrace h, sunEuler h, neg_mul_neg, Finset.mul_sum, sunSeries]
  apply Finset.sum_congr rfl
  intro k hk
  have hkq : k ≤ p / 4 := Nat.le_of_lt_succ (mem_range.mp hk)
  have hkn : 2 * k ≤ p / 2 := by omega
  have hpow : (6 : ZMod p) ^ (p / 2) * 6 ^ (p / 2 - 2 * k) * (6 ^ 2) ^ k = 1 := by
    have hn := sunDoubleHalf h
    rw [← pow_mul, ← pow_add, ← pow_add,
      show p / 2 + (p / 2 - 2 * k) + 2 * k = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one (sunSix h)
  have hc : 9 * (1 - t) / 2 = 6 ^ 2 * ((-4) ^ 2 * ((1 - t) / 128)) := by
    field_simp [sunTwo h, sun128 h]
    ring
  rw [show 4 * k = 2 * (2 * k) by omega, sunCentral h (2 * k) hkn,
    pow_mul (-4 : ZMod p) 2 k, hc, mul_pow (6 ^ 2 : ZMod p), mul_pow ((-4 : ZMod p) ^ 2)]
  symm
  calc
    _ = ((6 : ZMod p) ^ (p / 2) * 6 ^ (p / 2 - 2 * k) * (6 ^ 2) ^ k) *
        (((-4 : ZMod p) ^ 2) ^ k * ((p / 2).choose (2 * k) : ZMod p) *
          ((2 * k).choose k : ZMod p) * ((1 - t) / 128) ^ k) := by ring
    _ = _ := by rw [hpow, one_mul]

lemma sunChiMul {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    sunChi (x * y) = sunChi x * sunChi y := by
  simp only [sunChi, map_mul, Int.cast_mul]

lemma sunChangeTrace {p : ℕ} [Fact p.Prime] (h : 3 < p) (t : ZMod p) (ht : t ≠ 0) :
    (-sunChi (6 : ZMod p) * ∑ x : ZMod p, sunChi (sunCubicII ((2 - t) / t) x)) =
      -sunChi (-6 * t) * ∑ x : ZMod p, sunChi (sunCubicI t x) := by
  have hs : sunChi (-t) * sunChi (-t) = 1 := by
    rw [sunEuler h, ← pow_add, ← two_mul, sunDoubleHalf h]
    exact ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr ht)
  have hsum : (∑ x : ZMod p, sunChi (sunCubicI t x)) =
      sunChi (-t) * ∑ x : ZMod p, sunChi (sunCubicII ((2 - t) / t) x) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
    intro x
    rw [← sunChiMul, Equiv.neg_apply, sunCubicI, sunCubicII]
    congr 1
    field_simp [sunTwo h, ht]
    ring
  rw [hsum, show -6 * t = 6 * (-t) by ring, sunChiMul]
  symm
  calc
    _ = -sunChi (6 : ZMod p) * (sunChi (-t) * sunChi (-t)) *
        (∑ x : ZMod p, sunChi (sunCubicII ((2 - t) / t) x)) := by ring
    _ = _ := by rw [hs, mul_one]

theorem prove_claim_1 : claim_1 := by
  intro p hp h t
  refine ⟨?_, sunLegendreSeries h t, sunSeriesTrace h t⟩
  intro ht
  have hpos : (1 - (2 - t) / t) / 128 = (t - 1) / (64 * t) := by
    field_simp [ht, sun64 h, sun128 h]
    ring
  have hneg : (1 - -((2 - t) / t)) / 128 = 1 / (64 * t) := by
    field_simp [ht, sun64 h, sun128 h]
    ring
  have hp1 := sunLegendreSeries h ((2 - t) / t)
  rw [hpos] at hp1
  have hp2 := sunParity h (p / 4) ((2 - t) / t)
  rw [hp1, sunLegendreSeries h, hneg] at hp2
  have hroot := sunRootSeries h t ht
  have hh : (p - 1) / 2 = p / 2 := by
    have := sunOdd h
    omega
  rw [hh]
  refine ⟨hroot.trans (hp2.symm.trans hp1.symm), hp1, hp2, ?_⟩
  rw [← hp2, ← hpos, sunSeriesTrace h, sunChangeTrace h t ht]

end Audit.A11359
