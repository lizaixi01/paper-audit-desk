import Mathlib
import Audit.A1726
import Audit.A1726s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1726s1

open scoped BigOperators
open Audit.A1726 Audit.A1726s1

set_option maxHeartbeats 100000 in
theorem alternating_choose (m : ℕ) :
    (∑ r ∈ Finset.range (m+1),(-1:ℝ)^(m-r)*(m.choose r:ℝ)) = if m=0 then 1 else 0 := by
  have he := add_pow (1:ℝ) (-1) m
  simp only [add_neg_cancel,one_pow,one_mul] at he
  rw [← he]
  by_cases h : m=0
  · subst m; norm_num
  · rw [zero_pow h,if_neg h]

set_option maxHeartbeats 100000 in
theorem binomial_kernel (m j : ℕ) :
    (∑ l ∈ Finset.range (m+1),(-1:ℝ)^(m-l)*(m.choose l:ℝ)*(l.choose j:ℝ)) = if j=m then 1 else 0 := by
  by_cases hj : j ≤ m
  · have hsub : Finset.Icc j m ⊆ Finset.range (m+1) := by
      intro l hl; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hl).2)
    calc
      _ = ∑ l ∈ Finset.Icc j m,(-1:ℝ)^(m-l)*(m.choose l:ℝ)*(l.choose j:ℝ) := by
        symm
        apply Finset.sum_subset hsub
        intro l hl hnot
        have hlt : l<j := by
          by_contra hn
          exact hnot (Finset.mem_Icc.mpr ⟨by omega,Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)⟩)
        rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,mul_zero]
      _ = ∑ l ∈ Finset.Icc j m,(m.choose j:ℝ)*((-1:ℝ)^(m-l)*((m-j).choose (l-j):ℝ)) := by
        apply Finset.sum_congr rfl
        intro l hl
        calc
          _ = (-1:ℝ)^(m-l)*((m.choose l*l.choose j:ℕ):ℝ) := by push_cast; ring
          _ = _ := by rw [Nat.choose_mul (Finset.mem_Icc.mp hl).1]; push_cast; ring
      _ = (m.choose j:ℝ) * ∑ r ∈ Finset.range (m-j+1),(-1:ℝ)^((m-j)-r)*((m-j).choose r:ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij' (fun l _ => l-j) (fun r _ => r+j) ?_ ?_ ?_ ?_ ?_
        · intro l hl; have := Finset.mem_Icc.mp hl; exact Finset.mem_range.mpr (by omega)
        · intro r hr; have := Finset.mem_range.mp hr; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        · intro l hl; have := (Finset.mem_Icc.mp hl).1; omega
        · intro r hr; omega
        · intro l hl
          have := Finset.mem_Icc.mp hl
          rw [show (m-j)-(l-j)=m-l by omega]
      _ = _ := by
        rw [alternating_choose]
        by_cases h : j=m
        · subst j; simp only [Nat.sub_self,ite_true,Nat.choose_self,Nat.cast_one,mul_one]
        · rw [if_neg (by omega : m-j≠0),if_neg h,mul_zero]
  · rw [if_neg (by omega : j≠m)]
    apply Finset.sum_eq_zero
    intro l hl
    have hlt : l<j := by have := Finset.mem_range.mp hl; omega
    rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,mul_zero]

set_option maxHeartbeats 100000 in
theorem power_choose (l n : ℕ) :
    (l:ℝ)^n = ∑ j ∈ Finset.range (n+1), (n.stirlingSecond j:ℝ)*(j.factorial:ℝ)*(l.choose j:ℝ) := by
  have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial l n
  rw [show (l:ℝ)^n = ((l^n:ℕ):ℝ) by rw [Nat.cast_pow],h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  ring

set_option maxHeartbeats 100000 in
theorem stirling_bridge (n m : ℕ) : Sval n m = (n.stirlingSecond m : ℝ) := by
  unfold Sval
  have hsum : (∑ l ∈ Finset.range (m+1),(-1:ℝ)^(m-l)*(m.choose l:ℝ)*(l:ℝ)^n) =
      ∑ j ∈ Finset.range (n+1), (n.stirlingSecond j:ℝ)*(j.factorial:ℝ)*(if j=m then 1 else 0) := by
    calc
      _ = ∑ l ∈ Finset.range (m+1),∑ j ∈ Finset.range (n+1),
          (-1:ℝ)^(m-l)*(m.choose l:ℝ)*((n.stirlingSecond j:ℝ)*(j.factorial:ℝ)*(l.choose j:ℝ)) := by
        apply Finset.sum_congr rfl
        intro l hl
        rw [power_choose,Finset.mul_sum]
      _ = ∑ j ∈ Finset.range (n+1),∑ l ∈ Finset.range (m+1),
          (-1:ℝ)^(m-l)*(m.choose l:ℝ)*((n.stirlingSecond j:ℝ)*(j.factorial:ℝ)*(l.choose j:ℝ)) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← binomial_kernel m j,Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum]
  have hfac : (m.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases hm : m≤n
  · rw [Finset.sum_eq_single m]
    · rw [if_pos rfl,mul_one]
      field_simp [hfac]
    · intro j hj hne
      rw [if_neg hne,mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < m),Nat.cast_zero]
    have hzero : (∑ j ∈ Finset.range (n+1), (n.stirlingSecond j:ℝ)*(j.factorial:ℝ)*(if j=m then 1 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg (by have := Finset.mem_range.mp hj; omega : j≠m),mul_zero]
    rw [hzero,mul_zero]

set_option maxHeartbeats 100000 in
theorem matrix_bridge (k i : ℕ) : printedMatrix k i = Mmat (k-i+1) k i := by
  ext r c
  unfold printedMatrix Mmat Ment
  by_cases hc : c.val=0
  · rw [if_pos hc,if_pos hc,div_eq_mul_inv,mul_comm]
  · rw [if_neg hc,if_neg hc]
    by_cases he : i+c.val < i+r.val
    · rw [if_pos he,Nat.stirlingSecond_eq_zero_of_lt he,Nat.cast_zero]
    · rw [if_neg he,stirling_bridge]

set_option maxHeartbeats 100000 in
theorem coefficient_bridge (k i : ℕ) : printedB k i = bCoeff k i := by
  unfold printedB printedA bCoeff aCoeff Mdet
  rw [matrix_bridge]

set_option maxHeartbeats 100000 in
theorem sum_bridge (k : ℕ) (t : ℝ) :
    (∑ j ∈ Finset.range k, printedB k (j+1) * iteratedDeriv j (fun u : ℝ => 1/(1-Real.exp (-u))) t) =
      ∑ i ∈ Finset.Icc 1 k,bCoeff k i*iteratedDeriv (i-1) gFunc t := by
  refine Finset.sum_bij' (fun j _ => j+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; have := Finset.mem_range.mp hj; exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i hi; have := Finset.mem_Icc.mp hi; exact Finset.mem_range.mpr (by omega)
  · intro j hj; omega
  · intro i hi; have := (Finset.mem_Icc.mp hi).1; omega
  · intro j hj
    rw [coefficient_bridge,show j+1-1=j by omega]
    rfl

set_option maxHeartbeats 100000 in
theorem solution : Audit.A1726.claim_1 ↔ Audit.A1726s1.claim_1 := by
  unfold Audit.A1726.claim_1 Audit.A1726s1.claim_1
  constructor
  · intro H i k hi hik t ht
    rw [← sum_bridge]
    exact H k t (by omega) ht
  · intro H k t hk ht
    rw [sum_bridge]
    exact H 1 k le_rfl hk t ht

end Sub.S1726s1
