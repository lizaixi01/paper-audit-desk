import Mathlib
import Audit.A7099

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S7934

open Audit.A7099
open scoped Classical

lemma p1803_pow_expand (c : ℤ) (N : ℕ) :
    (1 + Polynomial.C c * Polynomial.X) ^ N
      = ∑ i ∈ Finset.range (N + 1), Polynomial.C (c ^ i * (Nat.choose N i : ℤ)) * Polynomial.X ^ i := by
  rw [add_pow]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hN1 : N + 1 - 1 - i = N - i := by omega
  rw [hN1]
  have hNi : N - (N - i) = i := by omega
  rw [hNi, Nat.choose_symm (by omega), one_pow]
  rw [mul_pow, ← Polynomial.C_pow]
  have hk : (↑(N.choose i) : Polynomial ℤ) = Polynomial.C ((N.choose i : ℕ) : ℤ) := by
    rw [← map_natCast (Polynomial.C : ℤ →+* Polynomial ℤ)]
  rw [hk, Polynomial.C_mul]
  ring

lemma p1803_coeff_pow (c : ℤ) (N i : ℕ) :
    ((1 + Polynomial.C c * Polynomial.X) ^ N : Polynomial ℤ).coeff i = c ^ i * (Nat.choose N i : ℤ) := by
  rw [p1803_pow_expand c N]
  simp only [Polynomial.C_mul_X_pow_eq_monomial]
  rw [← Polynomial.lcoeff_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [Polynomial.lcoeff_apply]
    simp
  · intro b hb hbi
    rw [Polynomial.lcoeff_apply]
    simp [Polynomial.coeff_monomial, hbi]
  · intro hi
    rw [Finset.mem_range] at hi
    rw [Polynomial.lcoeff_apply]
    have h0 : Nat.choose N i = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

noncomputable def pP1803 (q m x : ℕ) : Polynomial ℤ :=
  (1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (m - x) * (1 - Polynomial.X) ^ x

lemma p1803_KP_coeff (q m x t : ℕ) (hx : x ≤ m) :
    (pP1803 q m x).coeff t = krawtchouk q t x m := by
  rw [pP1803]
  have h1 : (1 - Polynomial.X : Polynomial ℤ) = 1 + Polynomial.C (-1) * Polynomial.X := by
    rw [show Polynomial.C (-1) = -(1 : Polynomial ℤ) by simp]
    ring
  rw [h1, Polynomial.coeff_mul]
  have hanti : (∑ x_1 ∈ Finset.HasAntidiagonal.antidiagonal t,
      ((1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (m - x)).coeff x_1.1
        * ((1 + Polynomial.C (-1) * Polynomial.X) ^ x).coeff x_1.2)
      = ∑ k ∈ Finset.range (t + 1),
      ((1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (m - x)).coeff k
        * ((1 + Polynomial.C (-1) * Polynomial.X) ^ x).coeff (t - k) :=
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p : ℕ × ℕ =>
      ((1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (m - x)).coeff p.1
        * ((1 + Polynomial.C (-1) * Polynomial.X) ^ x).coeff p.2) t
  rw [hanti]
  have hrefl : ∑ k ∈ Finset.range (t + 1),
        ((1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (m - x)).coeff (t - k)
          * ((1 + Polynomial.C (-1) * Polynomial.X) ^ x).coeff (t - (t - k))
      = ∑ k ∈ Finset.range (t + 1),
        ((1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (m - x)).coeff k
          * ((1 + Polynomial.C (-1) * Polynomial.X) ^ x).coeff (t - k) := by
    have h := Finset.sum_range_reflect (fun k =>
      ((1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X) ^ (m - x)).coeff k
        * ((1 + Polynomial.C (-1) * Polynomial.X) ^ x).coeff (t - k)) (t + 1)
    simpa only [Nat.add_sub_cancel] using h
  rw [← hrefl]
  rw [krawtchouk]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [show t - (t - k) = k by omega]
  rw [p1803_coeff_pow, p1803_coeff_pow]
  ring

lemma p1803_kr_zero (q m t : ℕ) :
    krawtchouk q t 0 m = ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) := by
  unfold krawtchouk
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hb0
    have h : Nat.choose 0 b = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb0)
    simp [h]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos t)) h0

lemma p1803_kr_one (q m t : ℕ) :
    krawtchouk q t 1 m = ((q : ℤ) - 1) ^ t * (Nat.choose (m - 1) t : ℤ)
      - (if t = 0 then 0 else ((q : ℤ) - 1) ^ (t - 1) * (Nat.choose (m - 1) (t - 1) : ℤ)) := by
  cases t with
  | zero => simp [krawtchouk]
  | succ s =>
    have hmain : krawtchouk q (s+1) 1 m
        = ((q:ℤ)-1)^(s+1) * (Nat.choose (m-1) (s+1) : ℤ) - ((q:ℤ)-1)^s * (Nat.choose (m-1) s : ℤ) := by
      unfold krawtchouk
      rw [Finset.sum_range_succ']
      rw [Finset.sum_eq_single 0]
      · simp
        ring
      · intro b hb hb0
        have h : Nat.choose 1 (b+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos s)) h0
    rw [hmain]
    simp

lemma p1803_kr_self (q m t : ℕ) :
    krawtchouk q t m m = (-1 : ℤ) ^ t * (Nat.choose m t : ℤ) := by
  unfold krawtchouk
  rw [Finset.sum_eq_single t]
  · simp
  · intro b hb hbt
    have hle : b ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hlt : b < t := lt_of_le_of_ne hle hbt
    have h : Nat.choose 0 (t - b) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h]
  · intro ht
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self t)) ht

lemma p1803_kr_sym (q m x t : ℕ) (hx : x ≤ m) (ht : t ≤ m) :
    ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) * krawtchouk q t x m
      = ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) * krawtchouk q x t m := by
  have hterm : ∀ j : ℕ, j ≤ x → j ≤ t → t - j ≤ m - x →
      ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) * ((-1) ^ j * ((q : ℤ) - 1) ^ (t - j)
        * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ))
      = ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) * ((-1) ^ j * ((q : ℤ) - 1) ^ (x - j)
        * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ)) := by
    intro j hjx hjt hcase
    have hchoose : Nat.choose m x * Nat.choose x j * Nat.choose (m - x) (t - j)
        = Nat.choose m t * Nat.choose t j * Nat.choose (m - t) (x - j) := by
      have hK : Nat.factorial j * Nat.factorial (x - j) * Nat.factorial (t - j)
          * Nat.factorial (m - (x + (t - j))) ≠ 0 := by positivity
      have e1 : Nat.choose m x * Nat.factorial x * Nat.factorial (m - x) = Nat.factorial m :=
        Nat.choose_mul_factorial_mul_factorial hx
      have e2 : Nat.choose x j * Nat.factorial j * Nat.factorial (x - j) = Nat.factorial x :=
        Nat.choose_mul_factorial_mul_factorial hjx
      have e3 : Nat.choose (m - x) (t - j) * Nat.factorial (t - j) * Nat.factorial (m - x - (t - j))
          = Nat.factorial (m - x) :=
        Nat.choose_mul_factorial_mul_factorial hcase
      have e4 : Nat.choose m t * Nat.factorial t * Nat.factorial (m - t) = Nat.factorial m :=
        Nat.choose_mul_factorial_mul_factorial ht
      have e5 : Nat.choose t j * Nat.factorial j * Nat.factorial (t - j) = Nat.factorial t :=
        Nat.choose_mul_factorial_mul_factorial hjt
      have hsum6 : x + (t - j) ≤ m := by omega
      have hxt : x + t ≤ m + j := by omega
      have h6 : x - j ≤ m - t := by omega
      have e6 : Nat.choose (m - t) (x - j) * Nat.factorial (x - j) * Nat.factorial (m - t - (x - j))
          = Nat.factorial (m - t) :=
        Nat.choose_mul_factorial_mul_factorial h6
      rw [Nat.sub_sub] at e3
      rw [Nat.sub_sub] at e6
      have hsub3 : t + (x - j) = x + (t - j) := by omega
      rw [hsub3] at e6
      have hLL : Nat.choose m x * Nat.choose x j * Nat.choose (m - x) (t - j)
          * (Nat.factorial j * Nat.factorial (x - j) * Nat.factorial (t - j)
            * Nat.factorial (m - (x + (t - j)))) = Nat.factorial m := by
        rw [← e1, ← e2, ← e3]
        ring
      have hRR : Nat.choose m t * Nat.choose t j * Nat.choose (m - t) (x - j)
          * (Nat.factorial j * Nat.factorial (x - j) * Nat.factorial (t - j)
            * Nat.factorial (m - (x + (t - j)))) = Nat.factorial m := by
        rw [← e4, ← e5, ← e6]
        ring
      have h := hLL.trans hRR.symm
      have h1 : Nat.choose m x * Nat.choose x j * Nat.choose (m - x) (t - j)
          ≤ Nat.choose m t * Nat.choose t j * Nat.choose (m - t) (x - j) :=
        Nat.le_of_mul_le_mul_right (by rw [h]) (Nat.pos_of_ne_zero hK)
      have h2 : Nat.choose m t * Nat.choose t j * Nat.choose (m - t) (x - j)
          ≤ Nat.choose m x * Nat.choose x j * Nat.choose (m - x) (t - j) :=
        Nat.le_of_mul_le_mul_right (by rw [h]) (Nat.pos_of_ne_zero hK)
      exact le_antisymm h1 h2
    have hchooseZ : (Nat.choose m x : ℤ) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)
        = (Nat.choose m t : ℤ) * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ) := by
      exact_mod_cast hchoose
    have hpow : ((q : ℤ) - 1) ^ x * ((q : ℤ) - 1) ^ (t - j)
        = ((q : ℤ) - 1) ^ t * ((q : ℤ) - 1) ^ (x - j) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have h1 : ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) * ((-1) ^ j * ((q : ℤ) - 1) ^ (t - j)
          * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ))
        = (-1) ^ j * (((q : ℤ) - 1) ^ x * ((q : ℤ) - 1) ^ (t - j))
          * ((Nat.choose m x : ℤ) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)) := by ring
    rw [h1, hpow, hchooseZ]
    ring
  have hL1 : krawtchouk q t x m
      = ∑ j ∈ Finset.range (min x t + 1),
          ((-1) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)) := by
    rw [krawtchouk]
    refine (Finset.sum_subset ?hsub ?hzero).symm
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j hj hjn
      rw [Finset.mem_range] at hj hjn
      have hxj : x < j := by
        by_contra h
        push_neg at h
        have h1 : min x t < j := by omega
        have h2 : j ≤ min x t := le_min h (by omega)
        omega
      have hc : Nat.choose x j = 0 := Nat.choose_eq_zero_of_lt hxj
      simp [hc]
  have hR1 : krawtchouk q x t m
      = ∑ j ∈ Finset.range (min x t + 1),
          ((-1) ^ j * ((q : ℤ) - 1) ^ (x - j) * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ)) := by
    rw [krawtchouk]
    refine (Finset.sum_subset ?hsub2 ?hzero2).symm
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j hj hjn
      rw [Finset.mem_range] at hj hjn
      have htj : t < j := by
        by_contra h
        push_neg at h
        have h1 : min x t < j := by omega
        have h2 : j ≤ min x t := le_min (by omega) h
        omega
      have hc : Nat.choose t j = 0 := Nat.choose_eq_zero_of_lt htj
      simp [hc]
  have hL : ((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ) * krawtchouk q t x m
      = ∑ j ∈ Finset.range (min x t + 1), (((q : ℤ) - 1) ^ x * (Nat.choose m x : ℤ))
          * ((-1) ^ j * ((q : ℤ) - 1) ^ (t - j) * (Nat.choose x j : ℤ) * (Nat.choose (m - x) (t - j) : ℤ)) := by
    rw [hL1, Finset.mul_sum]
  have hR : ((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ) * krawtchouk q x t m
      = ∑ j ∈ Finset.range (min x t + 1), (((q : ℤ) - 1) ^ t * (Nat.choose m t : ℤ))
          * ((-1) ^ j * ((q : ℤ) - 1) ^ (x - j) * (Nat.choose t j : ℤ) * (Nat.choose (m - t) (x - j) : ℤ)) := by
    rw [hR1, Finset.mul_sum]
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  by_cases hcase : t - j ≤ m - x
  · exact hterm j (by omega) (by omega) hcase
  · push_neg at hcase
    have h1 : Nat.choose (m - x) (t - j) = 0 := Nat.choose_eq_zero_of_lt hcase
    have h2 : Nat.choose (m - t) (x - j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

lemma p1803_coeff_X_derivative (P : Polynomial ℤ) (t : ℕ) :
    (Polynomial.X * Polynomial.derivative P).coeff t = (t : ℤ) * P.coeff t := by
  cases t with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    simp
  | succ s =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

lemma p1803_kr_rec (q m x t : ℕ) (hx : x ≤ m) (ht : t ≤ m) :
    ((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ)) * krawtchouk q t (x + 1) m
      - ((x : ℤ) + ((q : ℤ) - 1) * ((m : ℤ) - (x : ℤ)) - (q : ℤ) * (t : ℤ)) * krawtchouk q t x m
      + (x : ℤ) * krawtchouk q t (x - 1) m = 0 := by
  have hcx : ((m - x : ℕ) : ℤ) = (m : ℤ) - (x : ℤ) := Nat.cast_sub hx
  have hq : (Polynomial.C (q : ℤ) : Polynomial ℤ) = Polynomial.C ((q : ℤ) - 1) + 1 := by
    rw [show (1 : Polynomial ℤ) = Polynomial.C 1 by simp, ← Polynomial.C_add]
    congr 1
    ring
  set A : Polynomial ℤ := 1 + Polynomial.C ((q : ℤ) - 1) * Polynomial.X with hA
  set B : Polynomial ℤ := 1 - Polynomial.X with hB
  have hP : ∀ y : ℕ, pP1803 q m y = A ^ (m - y) * B ^ y := by
    intro y
    rw [pP1803, ← hA, ← hB]
  have hderA : Polynomial.derivative A = Polynomial.C ((q : ℤ) - 1) := by
    rw [hA, Polynomial.derivative_add, Polynomial.derivative_one, Polynomial.derivative_mul,
      Polynomial.derivative_C, Polynomial.derivative_X]
    simp
  have hderB : Polynomial.derivative B = -1 := by
    rw [hB, Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X]
    simp
  rcases eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    have hx0 : x = 0 := by omega
    have ht0 : t = 0 := by omega
    simp [hx0, ht0]
  rcases eq_zero_or_pos x with hx0 | hxpos
  · have hAm : A ^ m = A ^ (m - 1) * A := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega]
      rw [pow_add, pow_one]
    have hP0 : pP1803 q m 0 = A ^ m := by rw [hP 0]; simp
    have hP1 : pP1803 q m 1 = A ^ (m - 1) * B := by rw [hP 1]; simp
    have hder0 : Polynomial.derivative (pP1803 q m 0)
        = Polynomial.C (m : ℤ) * A ^ (m - 1) * Polynomial.C ((q : ℤ) - 1) := by
      rw [hP0, Polynomial.derivative_pow, hderA]
    have hmain : Polynomial.C ((0 : ℤ) + ((q : ℤ) - 1) * ((m - 0 : ℕ) : ℤ)) * pP1803 q m 0
        - Polynomial.C (((q : ℤ) - 1) * ((m - 0 : ℕ) : ℤ)) * pP1803 q m 1
        - Polynomial.C (0 : ℤ) * pP1803 q m (0 - 1)
        = Polynomial.C (q : ℤ) * (Polynomial.X * Polynomial.derivative (pP1803 q m 0)) := by
      rw [hder0, hP0, hP1]
      simp only [Nat.sub_zero, Nat.cast_zero, Polynomial.C_0, zero_mul, sub_zero]
      rw [hAm, hq]
      rw [hA, hB]
      simp only [map_add, map_mul, map_sub, map_pow, map_natCast, map_intCast, map_ofNat, map_neg, map_one, map_zero]
      ring
    have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff t) hmain
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hcoeff
    rw [p1803_coeff_X_derivative, p1803_KP_coeff q m 0 t (Nat.zero_le m),
      p1803_KP_coeff q m 1 t (by omega)] at hcoeff
    have hx0' : x = 0 := hx0
    rw [hx0'] 
    simp only [Nat.zero_mul, Int.cast_zero, Int.zero_mul, CharP.cast_eq_zero, zero_mul, sub_zero] at hcoeff ⊢
    linear_combination -hcoeff
  · rcases lt_or_eq_of_le hx with hxm | hxm
    · have hx1 : x + 1 ≤ m := hxm
      have hxm1 : x - 1 ≤ m := le_trans (Nat.sub_le _ _) hx
      have hAx : A ^ (m - x) = A ^ (m - x - 1) * A := by
        conv_lhs => rw [show m - x = (m - x - 1) + 1 by omega]
        rw [pow_add, pow_one]
      have hBx : B ^ x = B ^ (x - 1) * B := by
        conv_lhs => rw [show x = (x - 1) + 1 by omega]
        rw [pow_add, pow_one]
      have hPx : pP1803 q m x = A ^ (m - x - 1) * B ^ (x - 1) * (A * B) := by
        rw [hP x, hAx, hBx]
        ring
      have hexp : m - (x + 1) = m - x - 1 := by omega
      have hPx1 : pP1803 q m (x + 1) = A ^ (m - x - 1) * B ^ (x - 1) * B ^ 2 := by
        rw [hP (x + 1), hexp]
        have hBx2 : B ^ (x + 1) = B ^ (x - 1) * B ^ 2 := by
          conv_lhs => rw [show x + 1 = (x - 1) + 2 by omega]
          rw [pow_add]
        rw [hBx2]
        ring
      have hPxm1 : pP1803 q m (x - 1) = A ^ (m - x - 1) * B ^ (x - 1) * A ^ 2 := by
        rw [hP (x - 1)]
        have hAx2 : A ^ (m - (x - 1)) = A ^ (m - x - 1) * A ^ 2 := by
          conv_lhs => rw [show m - (x - 1) = (m - x - 1) + 2 by omega]
          rw [pow_add]
        rw [hAx2]
        ring
      have hder : Polynomial.derivative (pP1803 q m x)
          = A ^ (m - x - 1) * B ^ (x - 1) *
              (Polynomial.C ((m - x : ℕ) : ℤ) * Polynomial.C ((q : ℤ) - 1) * B - Polynomial.C (x : ℤ) * A) := by
        rw [hP x, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow,
          hderA, hderB]
        rw [hAx, hBx]
        ring
      have hE : Polynomial.C ((x : ℤ) + ((q : ℤ) - 1) * ((m - x : ℕ) : ℤ)) * (A * B)
          - Polynomial.C (((q : ℤ) - 1) * ((m - x : ℕ) : ℤ)) * B ^ 2
          - Polynomial.C (x : ℤ) * A ^ 2
          = Polynomial.C (q : ℤ) * (Polynomial.X * (Polynomial.C ((m - x : ℕ) : ℤ) * Polynomial.C ((q : ℤ) - 1) * B
              - Polynomial.C (x : ℤ) * A)) := by
        rw [hA, hB]
        simp only [map_add, map_mul, map_sub, map_pow, map_natCast, map_intCast, map_ofNat, map_neg, map_one, map_zero]
        ring
      have hfac : Polynomial.C ((x : ℤ) + ((q : ℤ) - 1) * ((m - x : ℕ) : ℤ)) * (A ^ (m - x - 1) * B ^ (x - 1) * (A * B))
          - Polynomial.C (((q : ℤ) - 1) * ((m - x : ℕ) : ℤ)) * (A ^ (m - x - 1) * B ^ (x - 1) * B ^ 2)
          - Polynomial.C (x : ℤ) * (A ^ (m - x - 1) * B ^ (x - 1) * A ^ 2)
          = A ^ (m - x - 1) * B ^ (x - 1) *
            (Polynomial.C ((x : ℤ) + ((q : ℤ) - 1) * ((m - x : ℕ) : ℤ)) * (A * B)
              - Polynomial.C (((q : ℤ) - 1) * ((m - x : ℕ) : ℤ)) * B ^ 2
              - Polynomial.C (x : ℤ) * A ^ 2) := by ring
      have hmain : Polynomial.C ((x : ℤ) + ((q : ℤ) - 1) * ((m - x : ℕ) : ℤ)) * pP1803 q m x
          - Polynomial.C (((q : ℤ) - 1) * ((m - x : ℕ) : ℤ)) * pP1803 q m (x + 1)
          - Polynomial.C (x : ℤ) * pP1803 q m (x - 1)
          = Polynomial.C (q : ℤ) * (Polynomial.X * Polynomial.derivative (pP1803 q m x)) := by
        rw [hder, hPx, hPx1, hPxm1, hfac, hE]
        ring
      have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff t) hmain
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hcoeff
      rw [p1803_coeff_X_derivative, p1803_KP_coeff q m x t hx, p1803_KP_coeff q m (x+1) t hx1,
        p1803_KP_coeff q m (x-1) t hxm1] at hcoeff
      rw [hcx] at hcoeff
      linear_combination -hcoeff
    · rw [hxm]
      have hPm : pP1803 q m m = B ^ m := by rw [hP m]; simp
      have hPm1 : pP1803 q m (m - 1) = A * B ^ (m - 1) := by
        rw [hP (m - 1)]
        have h1 : m - (m - 1) = 1 := by omega
        rw [h1, pow_one]
      have hder : Polynomial.derivative (pP1803 q m m) = Polynomial.C (m : ℤ) * B ^ (m - 1) * (-1) := by
        rw [hPm, Polynomial.derivative_pow, hderB]
      have hmain : Polynomial.C (m : ℤ) * pP1803 q m m - Polynomial.C (m : ℤ) * pP1803 q m (m - 1)
          = Polynomial.C (q : ℤ) * (Polynomial.X * Polynomial.derivative (pP1803 q m m)) := by
        rw [hder, hPm, hPm1]
        have hBm : B ^ m = B ^ (m - 1) * B := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_add, pow_one]
        rw [hBm, hq]
        rw [hA, hB]
        ring
      have hcoeff := congrArg (fun p : Polynomial ℤ => p.coeff t) hmain
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul] at hcoeff
      rw [p1803_coeff_X_derivative, p1803_KP_coeff q m m t (le_refl m),
        p1803_KP_coeff q m (m - 1) t (Nat.sub_le _ _)] at hcoeff
      linear_combination -hcoeff

theorem prove_claim_2 : Audit.A7099.claim_2 := by
  rw [Audit.A7099.claim_2]
  intro q m hq hm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact p1803_kr_zero q m t
  · intro t
    exact p1803_kr_one q m t
  · intro t
    exact p1803_kr_self q m t
  · intro x t hx ht
    exact p1803_kr_rec q m x t hx ht
  · intro x t hx ht
    exact p1803_kr_sym q m x t hx ht

end Sub.S7934
