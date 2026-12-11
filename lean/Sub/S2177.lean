import Mathlib
import Audit.A1634

set_option autoImplicit false

namespace Sub.S2177

open Polynomial

theorem solution : Audit.A1634.claim_9 := by
  intro K _ _ m n u hm _hn
  obtain ⟨q, r, hn_eq, hrlt⟩ :
      ∃ q r : ℕ, n = m * q + r ∧ r < m :=
    ⟨n / m, n % m, (Nat.div_add_mod n m).symm, Nat.mod_lt n hm⟩
  have ha0 : (u : K) ≠ 0 := Units.ne_zero u
  -- X^n - 1 = X^r * ((X^m)^q - (u.val)^q) + (X^r * (u.val)^q - 1)
  have hdecomp : (X ^ n - 1 : K[X]) =
      X ^ r * ((X ^ m) ^ q - C ((u : K) ^ q)) + (X ^ r * C ((u : K) ^ q) - 1) := by
    have e1 : (X : K[X]) ^ n = X ^ r * (X ^ m) ^ q := by
      conv_lhs => rw [hn_eq]
      rw [pow_add, pow_mul, mul_comm]
    rw [e1]; ring
  have h1 : (X ^ m - C (u : K) : K[X]) ∣ X ^ r * ((X ^ m) ^ q - C ((u : K) ^ q)) := by
    apply Dvd.dvd.mul_left
    have e2 : (C (u : K) : K[X]) ^ q = C ((u : K) ^ q) := (map_pow C _ _).symm
    rw [← e2]
    exact sub_dvd_pow_sub_pow _ _ _
  have hdvdiff : ((X ^ m - C (u : K)) ∣ (X ^ n - 1 : K[X])) ↔
      ((X ^ m - C (u : K)) ∣ (X ^ r * C ((u : K) ^ q) - 1 : K[X])) := by
    rw [hdecomp]
    constructor
    · intro h
      have h' := dvd_sub h h1
      rwa [add_sub_cancel_left] at h'
    · intro h
      exact dvd_add h1 h
  have hdeg : (X ^ m - C (u : K) : K[X]).natDegree = m := natDegree_X_pow_sub_C _
  have hrem_deg : (X ^ r * C ((u : K) ^ q) - 1 : K[X]).natDegree ≤ r := by
    have hle1 : (X ^ r * C ((u : K) ^ q) : K[X]).natDegree ≤ r := by
      calc (X ^ r * C ((u : K) ^ q) : K[X]).natDegree
          ≤ (X ^ r).natDegree + (C ((u : K) ^ q)).natDegree := natDegree_mul_le
        _ ≤ r + 0 := add_le_add (natDegree_X_pow_le r) (natDegree_C _).le
        _ = r := add_zero r
    have hle2 : (1 : K[X]).natDegree ≤ r := by simp
    exact (natDegree_sub_le _ _).trans (max_le hle1 hle2)
  have hdvd0 : ((X ^ m - C (u : K)) ∣ (X ^ r * C ((u : K) ^ q) - 1 : K[X])) ↔
      (X ^ r * C ((u : K) ^ q) - 1 : K[X]) = 0 := by
    constructor
    · intro h
      by_contra hne
      have hle := natDegree_le_of_dvd h hne
      rw [hdeg] at hle
      omega
    · intro h; rw [h]; exact dvd_zero _
  have hcoeff : ∀ k : ℕ, (X ^ r * C ((u : K) ^ q) - 1 : K[X]).coeff k =
      (if k = r then (u : K) ^ q else 0) - (if k = 0 then 1 else 0) := by
    intro k
    rw [coeff_sub, mul_comm (X ^ r) (C ((u : K) ^ q)), coeff_C_mul_X_pow]
    by_cases hkr : k = r <;> by_cases hk0 : k = 0 <;> simp [hkr, hk0, coeff_one]
  have hrem : (X ^ r * C ((u : K) ^ q) - 1 : K[X]) = 0 ↔ r = 0 ∧ u ^ q = 1 := by
    constructor
    · intro h0
      have hc : ∀ k : ℕ, (X ^ r * C ((u : K) ^ q) - 1 : K[X]).coeff k = 0 := by
        intro k; rw [h0]; simp
      by_cases hr0 : r = 0
      · refine ⟨hr0, ?_⟩
        have h00 := hc 0
        rw [hcoeff 0] at h00
        simp [hr0] at h00
        have haq : (u : K) ^ q = 1 := sub_eq_zero.mp h00
        apply Units.ext
        simp [haq]
      · exfalso
        have hzero : (u : K) ^ q = 0 := by
          have hrr := hc r
          rw [hcoeff r] at hrr
          simp [hr0] at hrr
        exact (pow_ne_zero q ha0) hzero
    · rintro ⟨hr0, hu⟩
      have haq : (u : K) ^ q = 1 := by
        have h := congrArg Units.val hu
        simpa using h
      subst hr0
      ext k
      rw [hcoeff k]
      simp only [coeff_zero]
      by_cases hk0 : k = 0 <;> simp [hk0, haq]
  rw [hdvdiff, hdvd0, hrem]
  constructor
  · rintro ⟨hr0, hu⟩
    have hn_eq0 : n = m * q := by rw [hn_eq, hr0, add_zero]
    have hord : orderOf u ∣ q := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [hn_eq0]
    exact Nat.mul_dvd_mul_left m hord
  · intro hdiv
    have hmdvd : m ∣ n := dvd_trans (dvd_mul_right m (orderOf u)) hdiv
    have hr0 : r = 0 := by
      have hmod : n % m = r := by
        rw [hn_eq, add_comm (m * q) r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrlt]
      rw [← hmod]
      exact Nat.dvd_iff_mod_eq_zero.mp hmdvd
    have hn_eq0 : n = m * q := by rw [hn_eq, hr0, add_zero]
    refine ⟨hr0, ?_⟩
    rw [← orderOf_dvd_iff_pow_eq_one]
    apply (Nat.mul_dvd_mul_iff_left hm).mp
    rw [← hn_eq0]
    exact hdiv

end Sub.S2177
