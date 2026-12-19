import Mathlib
import Audit.A3330

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8126

open Audit.A3330 Finset Filter Topology

-- Bound the deficit of the truncated mean by evaluating the probability
-- generating function at 1/2. The estimate includes q=1.
theorem deficit (k b : ℕ) {q : ℝ} (pq : 0 < q) (le : q ≤ 1) :
    (b:ℝ)-sSum k b q ≤ b*2^b*(1-q/2)^k := by
  let p := fun j => (k.choose j:ℝ)*q^j*(1-q)^(k-j)
  have pos (j) : 0 ≤ p j := by
    have := sub_nonneg.mpr le
    unfold p
    positivity
  have mgf (x : ℝ) : (∑ j∈range (k+1), p j*x^j)=(q*x+(1-q))^k := by
    rw [add_pow]
    exact sum_congr rfl fun j _ => by unfold p;rw [mul_pow];ring
  have one : ∑ j∈range (k+1), p j = 1 := by
    simpa using mgf 1
  have localLe (j : ℕ) : (b:ℝ)-min (j:ℝ) (b:ℝ) ≤ b*2^b*(1/2)^j := by
    rcases le_total b j with l|l
    · rw [min_eq_right (Nat.cast_le.mpr l),sub_self]
      positivity
    · rw [min_eq_left (Nat.cast_le.mpr l),one_div,inv_pow,←div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      exact mul_le_mul (by simp) (pow_le_pow_right₀ (by norm_num) l) (by positivity)
        (by positivity)
  calc
    _ = ∑ j∈range (k+1), p j*((b:ℝ)-min (j:ℝ) (b:ℝ)) := by
      simp_rw [mul_sub,sum_sub_distrib,←sum_mul,one,one_mul]
      rfl
    _ ≤ ∑ j∈range (k+1), p j*(b*2^b*(1/2)^j) := sum_le_sum
      (fun j _ => mul_le_mul_of_nonneg_left (localLe j) (pos j))
    _ = _ := by
      simp_rw [mul_left_comm (p _) ((b:ℝ)*2^b),←mul_sum,mgf]
      rw [show q*(1/2)+(1-q)=1-q/2 by ring]

theorem prove_claim_5 : Audit.A3330.claim_5 := by
  intro b hb q pq le
  have pb : 0<(b:ℝ) := Nat.cast_pos.mpr hb
  have large : ∀ᶠ k : ℕ in atTop, (b:ℝ) ≤ q*k := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((b:ℝ)/q))] with k h
    rw [mul_comm]
    exact (div_le_iff₀ pq).mp h
  have lim : Tendsto (fun k : ℕ => 1-(2:ℝ)^b*(1-q/2)^k) atTop (𝓝 1) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-q/2 by linarith)
      (by linarith)
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (h.const_mul ((2:ℝ)^b))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
  · filter_upwards [large] with k hk
    rw [min_eq_right hk,le_div_iff₀ pb]
    linarith [deficit k b pq le]
  · filter_upwards [large] with k hk
    rw [min_eq_right hk,div_le_one pb]
    exact (Audit.A3330.prove_claim_7 k b q pq.le le).trans (min_le_right _ _)

end Sub.S8126
