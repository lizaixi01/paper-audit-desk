import Mathlib
import Audit.A5225
import Audit.A5225s63

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5225s63

-- Structural revalidation and bounded arithmetic normalization of Sub.S8387 by ysuny1172.
open Finset Audit.A5225
open Audit.A5225s63 (orderOne)

theorem canonicalLaw {d : ℕ} (p : 0 < d) : orderOne d (fullL d unrestrictedL) := by
  constructor
  · simpa only [Nat.mul_zero,intL_zero] using fullL_mul p unrestrictedL 0
  intro n u
  by_cases s : d ∣ n
  · obtain ⟨m,rfl⟩ := s
    have v : 0 < m := Nat.pos_of_mul_pos_left u
    let a := intL d unrestrictedL
    have r : (∑ k ∈ range (m+1), ((d*m).choose (d*k):ℤ)*a k)=0 := by
      rw [sum_range_succ,Nat.choose_self,Nat.cast_one,one_mul]
      unfold a
      rw [intL_rec d unrestrictedL v]
      simp [acceptL,unrestrictedL]
    rw [←r]
    symm
    refine sum_bij (fun k _ => d*m - d*k) ?_ ?_ ?_ ?_
    · intro k h
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)⟩
    · intro i hi j hj t
      have i' := Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hi))
      have j' := Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp hj))
      exact Nat.eq_of_mul_eq_mul_left p (by omega)
    · intro j hj
      obtain ⟨l,w⟩ := mem_filter.mp hj
      obtain ⟨k,rfl⟩ := w
      have b := Nat.le_of_lt_succ (mem_range.mp l)
      have z := Nat.le_of_mul_le_mul_left b p
      exact ⟨m-k,mem_range.mpr (by omega),by rw [Nat.mul_sub,Nat.sub_sub_self b]⟩
    intro i t
    have h := Nat.mul_le_mul_left d (Nat.le_of_lt_succ (mem_range.mp t))
    rw [Nat.choose_symm h,Nat.sub_sub_self h,fullL_mul p]
  apply sum_eq_zero
  intro j hj
  obtain ⟨l,w⟩ := mem_filter.mp hj
  have t : ¬d ∣ n-j := fun h => s (by
    have k := Nat.dvd_add w h
    rwa [Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp l))] at k)
  simp [fullL,t]

theorem uniqueLaw {d : ℕ} {f g : ℕ → ℤ} (a : orderOne d f) (b : orderOne d g) :
    f=g := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n.eq_zero_or_pos with rfl|p
    · exact a.1.trans b.1.symm
    have r := (a.2 n p).trans (b.2 n p).symm
    rw [sum_filter,sum_filter,sum_range_succ',sum_range_succ'] at r
    simp only [dvd_zero,ite_true,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero] at r
    have t : (∑ i ∈ range n, if d ∣ i+1 then (n.choose (i+1):ℤ)*f (n-(i+1)) else 0) =
        ∑ i ∈ range n, if d ∣ i+1 then (n.choose (i+1):ℤ)*g (n-(i+1)) else 0 :=
      sum_congr rfl fun i _ => by rw [ih _ (by omega)]
    rw [t] at r
    exact add_left_cancel r

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5225.claim_63 ↔ Audit.A5225s63.claim_1 := by
  have a : orderOne 3 W := canonicalLaw (by norm_num)
  have b : orderOne 1 (fullL 1 unrestrictedL) := canonicalLaw (by norm_num)
  constructor
  · intro e V U c d n
    rw [uniqueLaw c a,uniqueLaw d b]
    have h := (e n).trans (highOneL (r:=1) (by norm_num) n)
    exact_mod_cast h
  intro h n
  rw [h _ _ a b n,highOneL (r:=1) (by norm_num)]

end Sub.S5225s63
