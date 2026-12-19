import Mathlib
import Audit.A1761

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8122

open Audit.A1761 Finset

theorem outside (steps : Finset GridStep) (n : ℕ) (u v : ℤ) (h : u < 0 ∨ v < 0) :
    confinedWalk steps n u v=0 := by
  cases n with
  | zero => rw [confinedWalk,ite_eq_right (by omega)]
  | succ n => rw [confinedWalk,ite_eq_left h]

theorem prove_claim_1 : Audit.A1761.claim_1 := by
  intro steps valid u v n
  cases n with
  | zero => rw [kernelCoeff,boundaryCoeff,confinedWalk];split <;> ring
  | succ n =>
    rw [kernelCoeff,boundaryCoeff]
    by_cases neg : u < 0 ∨ v < 0
    · rw [outside steps (n+1) u v neg,sub_zero,←sum_add_distrib,←sum_sub_distrib]
      refine sum_congr rfl ?_
      intro d hd
      obtain ⟨x,_,y,_,_⟩ := valid d hd
      by_cases a : u = -1 ∧ d.1 = -1
      · by_cases b : v = -1 ∧ d.2 = -1 <;> simp [a,b]
      by_cases b : v = -1 ∧ d.2 = -1
      · simp [a,b]
      have bad : u-d.1 < 0 ∨ v-d.2 < 0 := by omega
      simp [a,b,outside steps n _ _ bad]
    · have left : u≠ -1 := by omega
      have right : v≠ -1 := by omega
      rw [confinedWalk.eq_2,ite_eq_right neg,sub_self]
      simp [left,right]

end Sub.S8122
