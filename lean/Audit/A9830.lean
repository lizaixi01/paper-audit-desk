import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9830

open Finset
open scoped BigOperators PowerSeries

noncomputable def D3L : ℂ := Complex.I * ↑(Real.sqrt 3)

noncomputable def omegaL : ℂ := (-1+D3L)/2

theorem D3L_sq : D3L^2 = -3 := by
  rw [D3L,mul_pow,Complex.I_sq,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem omegaL_sq : omegaL^2 = (-1-D3L)/2 := by
  rw [omegaL]
  linear_combination D3L_sq / 4

theorem omegaL_cube : omegaL^3 = 1 := by
  rw [pow_succ,omegaL_sq,omegaL]
  linear_combination - D3L_sq / 4

theorem omegaL_ne : omegaL ≠ 1 := by
  intro h
  have he : D3L = 3 := by rw [omegaL] at h; linear_combination 2*h
  have hd := D3L_sq
  rw [he] at hd
  norm_num at hd

theorem omegaL_prim : IsPrimitiveRoot omegaL 3 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) omegaL_cube
  intro j hj hl
  interval_cases j
  · simpa only [pow_one] using omegaL_ne
  intro hh
  have he := omegaL_cube
  rw [pow_succ,hh,one_mul] at he
  exact omegaL_ne he

theorem geomFilterL {d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d) (n : ℕ) :
    ∑ j ∈ range d, (z^n)^j = if d ∣ n then (d:ℂ) else 0 := by
  split
  next h => simp [(hz.pow_eq_one_iff_dvd _).mpr h]
  next h =>
    rw [geom_sum_eq (mt (hz.pow_eq_one_iff_dvd _).mp h),← pow_mul,mul_comm n d,
      pow_mul,hz.pow_eq_one,one_pow,sub_self,zero_div]

theorem rootWeightL {r : ℕ} (hr : r < 3) (k : ℕ) :
    ∑ j ∈ range 3, (omegaL^j)^(3-r)*(omegaL^j)^k =
      if k%3=r then (3:ℂ) else 0 := by
  have he (j : ℕ) : (omegaL^j)^(3-r)*(omegaL^j)^k = (omegaL^(3-r+k))^j := by
    rw [← pow_add,← pow_mul,← pow_mul,mul_comm]
  simp only [he,geomFilterL omegaL_prim]
  norm_num [show 3 ∣ 3-r+k ↔ k%3=r by omega]

noncomputable def filteredL (N r : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (N/3+1), (N.choose (3*k+r):ℂ)*x^(3*k+r)

noncomputable def complexMeanL (N r : ℕ) (x : ℂ) : ℂ :=
  (1/3)*∑ j ∈ range 3, (omegaL^j)^(3-r)*(1+omegaL^j*x)^N

theorem filterL_sum (N r : ℕ) (hr : r < 3) (x : ℂ) :
    filteredL N r x = ∑ j ∈ range (N+1), if j%3=r then (N.choose j : ℂ)*x^j else 0 := by
  let S := (range (N/3+1)).filter fun k => 3*k+r ≤ N
  have he : filteredL N r x = ∑ k ∈ S, (N.choose (3*k+r):ℂ)*x^(3*k+r) := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hk'
    have hlt : N < 3*k+r := lt_of_not_ge (fun ht => hk' (mem_filter.mpr ⟨hk,ht⟩))
    rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,zero_mul]
  rw [he]
  apply sum_of_injOn (fun k => 3*k+r)
  · intro i _ j _ h; change 3*i+r=3*j+r at h;omega
  · intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  · intro i hi hn
    have hu : i%3 ≠ r := by
      intro hx
      have hle := mem_range.mp hi
      exact hn ⟨i/3,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by change 3*(i/3)+r=i; omega⟩
    simp [hu]
  intro i _
  rw [ite_eq_left_iff.mpr (by omega)]

theorem filterEvalL : ∀ N r : ℕ, r < 3 → ∀ x : ℂ, filteredL N r x = complexMeanL N r x := by
  intro N r hr x
  rw [filterL_sum _ _ hr,complexMeanL]
  simp_rw [add_comm (1:ℂ),add_pow,one_pow,mul_one,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have he (j : ℕ) : (1/3:ℂ)*((omegaL^j)^(3-r)*((omegaL^j*x)^i*(N.choose i:ℂ))) =
      ((N.choose i:ℂ)*x^i/3) * ((omegaL^j)^(3-r)*(omegaL^j)^i) := by rw [mul_pow];ring
  simp only [he,← Finset.mul_sum,rootWeightL hr]
  split <;> ring

theorem mean_zero (N : ℕ) (x : ℂ) : complexMeanL N 0 x =
    (1/3) * ∑ j ∈ range 3, (1+omegaL^j*x)^N := by
  have w (j : ℕ) : (omegaL^j)^3 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, omegaL_cube, one_pow]
  simp only [complexMeanL, Nat.sub_zero, w, one_mul]

theorem mean_one (N : ℕ) (x : ℂ) : complexMeanL N 1 x =
    (1/3) * ∑ j ∈ range 3, omegaL^(2*j)*(1+omegaL^j*x)^N := by
  have w (j : ℕ) : (omegaL^j)^(3-1:ℕ) = omegaL^(2*j) := by
    rw [← pow_mul, mul_comm]
  simp only [complexMeanL, w]

theorem mean_two (N : ℕ) (x : ℂ) : complexMeanL N 2 x =
    (1/3) * ∑ j ∈ range 3, omegaL^j*(1+omegaL^j*x)^N := by
  simp only [complexMeanL, show 3-2=1 by decide, pow_one]

-- [REPAIR] State the seven polynomial identities containing x on the right
-- individually, with their printed summation endpoints. In particular for
-- N=3n only the residue zero formula belongs here. The two other displays
-- at that degree omit x and are not asserted in this claim.
-- The identities also hold for n=0 (the fourth left sum is then empty).
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ x : ℂ,
    (∑ k ∈ range (n+1), (Nat.choose (3*n) (3*k) : ℂ) * x^(3*k)) =
      (1/3) * ∑ j ∈ range 3, (1+omegaL^j*x)^(3*n) ∧
    (∑ k ∈ range (n+1), (Nat.choose (3*n+1) (3*k) : ℂ) * x^(3*k)) =
      (1/3) * ∑ j ∈ range 3, (1+omegaL^j*x)^(3*n+1) ∧
    (∑ k ∈ range (n+1), (Nat.choose (3*n+1) (3*k+1) : ℂ) * x^(3*k+1)) =
      (1/3) * ∑ j ∈ range 3, omegaL^(2*j)*(1+omegaL^j*x)^(3*n+1) ∧
    (∑ k ∈ range n, (Nat.choose (3*n+1) (3*k+2) : ℂ) * x^(3*k+2)) =
      (1/3) * ∑ j ∈ range 3, omegaL^j*(1+omegaL^j*x)^(3*n+1) ∧
    (∑ k ∈ range (n+1), (Nat.choose (3*n+2) (3*k) : ℂ) * x^(3*k)) =
      (1/3) * ∑ j ∈ range 3, (1+omegaL^j*x)^(3*n+2) ∧
    (∑ k ∈ range (n+1), (Nat.choose (3*n+2) (3*k+1) : ℂ) * x^(3*k+1)) =
      (1/3) * ∑ j ∈ range 3, omegaL^(2*j)*(1+omegaL^j*x)^(3*n+2) ∧
    (∑ k ∈ range (n+1), (Nat.choose (3*n+2) (3*k+2) : ℂ) * x^(3*k+2)) =
      (1/3) * ∑ j ∈ range 3, omegaL^j*(1+omegaL^j*x)^(3*n+2)

theorem prove_claim_1 : claim_1 := by
  intro n x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := filterEvalL (3*n) 0 (by decide) x
    rw [filteredL, show (3*n)/3=n by omega, mean_zero] at h
    exact h
  · have h := filterEvalL (3*n+1) 0 (by decide) x
    rw [filteredL, show (3*n+1)/3=n by omega, mean_zero] at h
    exact h
  · have h := filterEvalL (3*n+1) 1 (by decide) x
    rw [filteredL, show (3*n+1)/3=n by omega, mean_one] at h
    exact h
  · have h := filterEvalL (3*n+1) 2 (by decide) x
    rw [filteredL, show (3*n+1)/3=n by omega, mean_two] at h
    rw [sum_range_succ, Nat.choose_eq_zero_of_lt (show 3*n+1 < 3*n+2 by omega),
      Nat.cast_zero,zero_mul,add_zero] at h
    exact h
  · have h := filterEvalL (3*n+2) 0 (by decide) x
    rw [filteredL, show (3*n+2)/3=n by omega, mean_zero] at h
    exact h
  · have h := filterEvalL (3*n+2) 1 (by decide) x
    rw [filteredL, show (3*n+2)/3=n by omega, mean_one] at h
    exact h
  · have h := filterEvalL (3*n+2) 2 (by decide) x
    rw [filteredL, show (3*n+2)/3=n by omega, mean_two] at h
    exact h

end Audit.A9830
