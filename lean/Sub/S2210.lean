import Mathlib
import Audit.A2172

set_option autoImplicit false

namespace Sub.S2210

theorem solution : Audit.A2172.claim_1 := by
  intro R S _ _ _ hinj hint x
  constructor
  · intro hx
    obtain ⟨u, hu⟩ := hx
    let y : S := (u⁻¹ : Sˣ)
    have hxy : algebraMap R S x * y = 1 := by
      have hu' : (u : S) = algebraMap R S x := hu
      rw [← hu']
      exact u.mul_inv
    have hyx : y * algebraMap R S x = 1 := by
      rw [mul_comm, hxy]
    obtain ⟨p, hp, hpeval⟩ := hint y
    cases hn : p.natDegree with
    | zero =>
      have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp hn
      rw [hp1, Polynomial.eval₂_one] at hpeval
      have h10 : algebraMap R S (1 : R) = algebraMap R S (0 : R) := by
        simpa using hpeval
      have hR : (1 : R) = 0 := hinj h10
      have : Subsingleton R := subsingleton_of_zero_eq_one hR.symm
      exact isUnit_of_subsingleton x
    | succ m =>
      have hsum : Polynomial.eval₂ (algebraMap R S) y p =
          (∑ i ∈ Finset.range (m + 1), algebraMap R S (p.coeff i) * y ^ i) + y ^ (m + 1) := by
        rw [Polynomial.eval₂_eq_sum_range, hn, Finset.sum_range_succ]
        have hlc : p.coeff (m + 1) = 1 := by
          rw [← hn]
          exact hp.coeff_natDegree
        rw [hlc, map_one, one_mul]
      rw [hpeval] at hsum
      have hmul := congrArg (· * (algebraMap R S x) ^ m) hsum
      simp only [zero_mul, add_mul, Finset.sum_mul] at hmul
      have hterm : ∀ i ∈ Finset.range (m + 1),
          algebraMap R S (p.coeff i) * y ^ i * (algebraMap R S x) ^ m =
            algebraMap R S (p.coeff i * x ^ (m - i)) := by
        intro i hi
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hm : m = i + (m - i) := (Nat.add_sub_cancel' him).symm
        calc algebraMap R S (p.coeff i) * y ^ i * (algebraMap R S x) ^ m
            = algebraMap R S (p.coeff i) * (y ^ i * (algebraMap R S x) ^ (i + (m - i))) := by
                rw [← hm]; ring
          _ = algebraMap R S (p.coeff i) *
                ((y * algebraMap R S x) ^ i * (algebraMap R S x) ^ (m - i)) := by
                rw [pow_add, ← mul_assoc (y ^ i), ← mul_pow]
          _ = algebraMap R S (p.coeff i) * (algebraMap R S x) ^ (m - i) := by
                rw [hyx, one_pow, one_mul]
          _ = algebraMap R S (p.coeff i * x ^ (m - i)) := by
                rw [map_mul, map_pow]
      have htop : y ^ (m + 1) * (algebraMap R S x) ^ m = y := by
        calc y ^ (m + 1) * (algebraMap R S x) ^ m
            = y * (y ^ m * (algebraMap R S x) ^ m) := by rw [pow_succ', mul_assoc]
          _ = y * (y * algebraMap R S x) ^ m := by rw [← mul_pow]
          _ = y := by rw [hyx, one_pow, mul_one]
      have hsum_congr :
          ∑ i ∈ Finset.range (m + 1), algebraMap R S (p.coeff i) * y ^ i * (algebraMap R S x) ^ m =
          algebraMap R S (∑ i ∈ Finset.range (m + 1), p.coeff i * x ^ (m - i)) := by
        rw [Finset.sum_congr rfl hterm, map_sum]
      rw [hsum_congr, htop] at hmul
      let r : R := - ∑ i ∈ Finset.range (m + 1), p.coeff i * x ^ (m - i)
      have hy_eq : algebraMap R S r = y := by
        dsimp [r]
        rw [map_neg]
        exact neg_eq_of_add_eq_zero_right hmul.symm
      have hxr : x * r = 1 := by
        apply hinj
        rw [map_mul, map_one, hy_eq, hxy]
      exact ⟨⟨x, r, hxr, mul_comm x r ▸ hxr⟩, rfl⟩
  · intro hx
    exact hx.map (algebraMap R S)

end Sub.S2210
