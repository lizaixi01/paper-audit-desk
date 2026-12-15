import Mathlib
import Audit.A3244
import Audit.A3244s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3244s12

theorem solution : Audit.A3244.claim_12 ↔ Audit.A3244s12.claim_1 := by
  constructor
  · intro h12
    obtain ⟨N, hN⟩ := h12 5 (by norm_num)
    set n := 6 * N + 4 with hn
    have hnN : N ≤ n := by omega
    have hcong0 := hN n hnN 0 1 (by norm_num)
    have hcong : (9 * n).choose 3 ≡ 3 * n [MOD 243] := by
      have e1 : (3 * n).choose 1 = 3 * n := Nat.choose_one_right _
      simpa [e1] using hcong0
    have e2 : ((9 * n).choose 2) * 2 = (9 * n) * (9 * n - 1) := by
      have h := Nat.choose_succ_right_eq (9 * n) 1
      simpa using h
    have e3 : ((9 * n).choose 3) * 3 = ((9 * n).choose 2) * (9 * n - 2) := by
      have h := Nat.choose_succ_right_eq (9 * n) 2
      simpa using h
    have e6 : ((9 * n).choose 3) * 6 = (9 * n) * (9 * n - 1) * (9 * n - 2) := by
      calc ((9 * n).choose 3) * 6 = (((9 * n).choose 3) * 3) * 2 := by ring
        _ = (((9 * n).choose 2) * (9 * n - 2)) * 2 := by rw [e3]
        _ = (((9 * n).choose 2) * 2) * (9 * n - 2) := by ring
        _ = (9 * n) * (9 * n - 1) * (9 * n - 2) := by rw [e2]
    have e2eq : ((9 * n).choose 3) * 2 = (3 * n) * (9 * n - 1) * (9 * n - 2) := by
      have h3 : 3 * (((9 * n).choose 3) * 2) = 3 * ((3 * n) * (9 * n - 1) * (9 * n - 2)) := by
        calc 3 * (((9 * n).choose 3) * 2) = ((9 * n).choose 3) * 6 := by ring
          _ = (9 * n) * (9 * n - 1) * (9 * n - 2) := e6
          _ = 3 * ((3 * n) * (9 * n - 1) * (9 * n - 2)) := by ring
      exact Nat.mul_left_cancel (by norm_num) h3
    have c1 : (((9 * n - 1 : ℕ)) : ZMod 243) = 9 * (n : ZMod 243) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have c2 : (((9 * n - 2 : ℕ)) : ZMod 243) = 9 * (n : ZMod 243) - 2 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have c3 : (((3 * n - 1 : ℕ)) : ZMod 243) = 3 * (n : ZMod 243) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hz : (((9 * n).choose 3 : ℕ) : ZMod 243) = ((3 * n : ℕ) : ZMod 243) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hz
    have hz2raw := congrArg (fun x : ℕ => (x : ZMod 243)) e2eq
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hz2raw
    rw [c1, c2] at hz2raw
    have hzero : (81 : ZMod 243) * ((n : ZMod 243) ^ 2 * (3 * (n : ZMod 243) - 1)) = 0 := by
      linear_combination -hz2raw + 2 * hz
    have hXcast : (((81 * (n ^ 2 * (3 * n - 1)) : ℕ)) : ZMod 243) = 0 := by
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, c3]
      linear_combination hzero
    have hdvd : 243 ∣ 81 * (n ^ 2 * (3 * n - 1)) := by
      apply Nat.modEq_zero_iff_dvd.mp
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa using hXcast
    have hdvd3 : 3 ∣ n ^ 2 * (3 * n - 1) := by
      obtain ⟨c, hc⟩ := hdvd
      use c
      have h81 : 81 * (n ^ 2 * (3 * n - 1)) = 81 * (3 * c) := by
        rw [hc]
        ring
      exact Nat.mul_left_cancel (by norm_num) h81
    have hn3 : n % 3 = 1 := by omega
    have hnot : ¬ 3 ∣ n ^ 2 * (3 * n - 1) := by
      rw [Nat.dvd_iff_mod_eq_zero]
      have hsq : (n ^ 2) % 3 = 1 := by
        rw [pow_two, Nat.mul_mod, hn3]
      have hlin : (3 * n - 1) % 3 = 2 := by omega
      rw [Nat.mul_mod, hsq, hlin]
      norm_num
    exact (hnot hdvd3).elim
  · intro h1
    obtain ⟨hfirst, -⟩ := h1 1 (by norm_num)
    have hs : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsum : Audit.A3244s12.ωc ^ 2 + Audit.A3244s12.ωc + 1 = 0 := by
      apply Complex.ext <;> simp [Audit.A3244s12.ωc, pow_two] <;> ring_nf <;> linarith [hs]
    have hω3 : Audit.A3244s12.ωc ^ 3 = 1 := by
      linear_combination (Audit.A3244s12.ωc - 1) * hsum
    have hL : (∑ k ∈ Finset.range 1, (Nat.choose (3 * 1) (3 * k + 1) : ℂ) * (-1 : ℂ) ^ ((k : ℤ) - 1)) = -3 := by
      norm_num [Finset.sum_range_succ]
    have e1 : (1 : ℂ) + Audit.A3244s12.ωc = -Audit.A3244s12.ωc ^ 2 := by
      linear_combination hsum
    have e2 : (1 : ℂ) + Audit.A3244s12.ωc ^ 2 = -Audit.A3244s12.ωc := by
      linear_combination hsum
    have h8 : Audit.A3244s12.ωc ^ 8 = Audit.A3244s12.ωc ^ 2 := by
      calc Audit.A3244s12.ωc ^ 8 = (Audit.A3244s12.ωc ^ 3) ^ 2 * Audit.A3244s12.ωc ^ 2 := by ring
        _ = Audit.A3244s12.ωc ^ 2 := by rw [hω3]; norm_num
    have h7 : Audit.A3244s12.ωc ^ 7 = Audit.A3244s12.ωc := by
      calc Audit.A3244s12.ωc ^ 7 = (Audit.A3244s12.ωc ^ 3) ^ 2 * Audit.A3244s12.ωc := by ring
        _ = Audit.A3244s12.ωc := by rw [hω3]; norm_num
    have ht0 : Audit.A3244s12.ωc ^ (2 * 0) * (1 + Audit.A3244s12.ωc ^ 0) ^ (3 * 1) = 8 := by
      norm_num
    have ht1 : Audit.A3244s12.ωc ^ (2 * 1) * (1 + Audit.A3244s12.ωc ^ 1) ^ (3 * 1) = -Audit.A3244s12.ωc ^ 2 := by
      calc Audit.A3244s12.ωc ^ (2 * 1) * (1 + Audit.A3244s12.ωc ^ 1) ^ (3 * 1)
          = Audit.A3244s12.ωc ^ 2 * (-Audit.A3244s12.ωc ^ 2) ^ 3 := by simp [e1]
        _ = -Audit.A3244s12.ωc ^ 8 := by ring
        _ = -Audit.A3244s12.ωc ^ 2 := by rw [h8]
    have ht2 : Audit.A3244s12.ωc ^ (2 * 2) * (1 + Audit.A3244s12.ωc ^ 2) ^ (3 * 1) = -Audit.A3244s12.ωc := by
      calc Audit.A3244s12.ωc ^ (2 * 2) * (1 + Audit.A3244s12.ωc ^ 2) ^ (3 * 1)
          = Audit.A3244s12.ωc ^ 4 * (-Audit.A3244s12.ωc) ^ 3 := by simp [e2]
        _ = -Audit.A3244s12.ωc ^ 7 := by ring
        _ = -Audit.A3244s12.ωc := by rw [h7]
    have hS : (∑ j ∈ Finset.range 3, Audit.A3244s12.ωc ^ (2 * j) * (1 + Audit.A3244s12.ωc ^ j) ^ (3 * 1)) = 9 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, ht0, ht1, ht2]
      linear_combination -hsum
    rw [hL, hS] at hfirst
    norm_num at hfirst

end Sub.S3244s12
