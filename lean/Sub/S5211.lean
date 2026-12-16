import Audit.A5179
import Audit.A5179s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5211

open Audit.A5179
open Audit.A5179s1
open Filter Topology

theorem coeff0 : stieltjesCoeff 0 = Real.eulerMascheroniConstant := by
  unfold stieltjesCoeff
  apply Tendsto.limUnder_eq
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
    pow_zero,one_div,Nat.cast_zero,zero_add,pow_one,div_one] using Real.tendsto_harmonic_sub_log

theorem coeff2 : cTwo = c₂ := by rw [cTwo,c₂,coeff0]

theorem coeff3 : cThree = c₃ := by
  rw [cThree,c₃,coeff0]
  rfl

theorem coeff4 : cFour = c₄ := by
  rw [cFour,c₄,coeff0]
  rfl

theorem logPoly (a b c d x : ℝ) : logMain a b c d x = mainTerm a b c d x := by
  unfold logMain mainTerm
  ring

theorem factorSum (x : ℝ) : divFourSum x = count4 x := by
  apply Finset.sum_congr rfl
  intro n _
  rw [fourth,← Nat.map_div_right_divisors,Finset.sum_map]
  rfl

theorem solution : Audit.A5179.claim_1 ↔ Audit.A5179s1.claim_1 := by
  unfold Audit.A5179.claim_1 Audit.A5179s1.claim_1
  have e : (4.48 : ℝ) = 448/100 := by norm_num
  simp only [factorSum,logPoly,coeff2,coeff3,coeff4,e]
  rfl

end Sub.S5211
