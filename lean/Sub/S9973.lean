import Audit.A9079

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9973

open Audit.A9079
open scoped Matrix

abbrev Acts := Fin 3
abbrev SA := Unit × Acts

noncomputable def game : MDPStruct Unit Acts where
  reward _ := ![1,0,0]
  trans _ _ _ := 1
  trans_nonneg _ _ _ := zero_le_one
  trans_sum _ _ := by simp

noncomputable def uniformB (_ : Unit) (_ : Acts) : ℝ := 1/3
noncomputable def policyP (_ : Unit) : Acts → ℝ := ![1/8,3/4,1/8]
noncomputable def startDist (_ : Unit) : ℝ := 1
noncomputable def steps (_ : ℕ) : ℝ := 1/10
noncomputable def phi : Matrix SA Unit ℝ :=
  Matrix.of fun x _ => (![1,1,-1] : Fin 3 → ℝ) x.2
noncomputable def weights : Matrix SA SA ℝ :=
  Matrix.diagonal fun _ => 1/3
noncomputable def gains : SA → ℝ := fun x => game.reward x.1 x.2

theorem policies :
    IsPolicyFamily policyP ∧ IsPolicyFamily uniformB ∧ ∀ s a, 0 < uniformB s a := by
  refine ⟨fun s => ⟨?_,?_⟩,fun s => ⟨fun a => by norm_num [uniformB],?_⟩,
    fun s a => by norm_num [uniformB]⟩
  · intro a
    fin_cases a <;> norm_num [policyP]
  · norm_num [policyP,Acts,Fin.sum_univ_succ]
  · norm_num [uniformB,Acts,Fin.sum_univ_succ]

theorem visits : DiscountedOccupancy game uniformB startDist (1/2) = startDist := by
  have h : ∀ n s, DistIter startDist (PolicyKernel game uniformB) n s = 1 := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro s
      rw [DistIter]
      simp only [PushDist,ih]
      norm_num [PolicyKernel,game,uniformB,Acts,Fin.sum_univ_succ]
  funext s
  unfold DiscountedOccupancy
  simp only [h,mul_one]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num [startDist]

theorem invertibleGram : phi.transpose * weights * phi = 1 := by
  ext i j
  cases i
  cases j
  norm_num [Matrix.mul_apply, phi, weights, Matrix.diagonal_apply, Function.swap, Fintype.sum_prod_type,
    Fin.sum_univ_succ, Matrix.one_apply, SA, Acts]

theorem denPositive : D1Den phi weights policyP uniformB = 5/36 := by
  unfold D1Den D1A0SA
  rw [invertibleGram,inv_one,Matrix.mul_one]
  norm_num [D1DeltaSA, policyP, uniformB, weights, phi, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.diagonal_apply, Function.swap, Fintype.sum_prod_type, Fin.sum_univ_succ, SA, Acts]

theorem numZero : D1Num phi weights gains = 0 := by
  unfold D1Num D1A0SA
  rw [invertibleGram,inv_one,Matrix.mul_one]
  norm_num [gains, game, weights, phi, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.diagonal_apply, Matrix.one_apply, Function.swap, Fintype.sum_prod_type, Fin.sum_univ_succ, SA, Acts]

theorem targetFirst : D1Target game policyP (1/2) 0 = gains := by
  funext x
  simp [gains,D1Target,Bellman,PolicyExp]

theorem cqlValue :
    (∑ s : Unit, startDist s * PolicyExp (policyP s)
      (LinearCQLIter game phi weights policyP uniformB (1/2) steps 0 1 s)) = 7/32 := by
  simp only [LinearCQLIter,targetFirst,D1QhatVec,invertibleGram,inv_one]
  norm_num [PolicyExp,startDist,steps,D1DeltaSA,policyP,uniformB,weights,gains,game,phi,
    Matrix.mulVec, dotProduct, Matrix.one_apply,Matrix.diagonal_apply,Function.swap, Fintype.sum_prod_type,
    Fin.sum_univ_succ, SA, Acts]

theorem trueValue :
    (∑ s : Unit, startDist s * PolicyExp (policyP s)
      (TrueIter game policyP (1/2) 0 1 s)) = 1/8 := by
  norm_num [TrueIter, Bellman, PolicyExp, startDist, policyP, game, Acts, Fin.sum_univ_succ]

theorem solution : ¬ Audit.A9079.claim_1 := by
  intro h
  have hd : IsStateDist startDist := ⟨fun _ => zero_le_one, by simp [startDist]⟩
  have hx := h Unit Acts Unit game uniformB policyP startDist 0 (1/2) steps 0 phi
    policies.1 policies.2.1 policies.2.2 hd (by norm_num) (by norm_num)
  have hz : (fun s a => (phi.mulVec (0 : Unit → ℝ)) (s,a)) = (0 : Unit → Acts → ℝ) := by
    funext s a
    simp
  dsimp only at hx
  have hw : (Matrix.diagonal (fun x : SA => startDist x.1 * uniformB x.1 x.2)) = weights := by
    simp only [startDist, uniformB, one_mul, weights]
  rw [visits,hz,hw] at hx
  have hgram : IsUnit (phi.transpose * weights * phi) := by rw [invertibleGram]; exact isUnit_one
  have hn : D1Den phi weights policyP uniformB ≠ 0 := by rw [denPositive]; norm_num
  specialize hx hgram hn
  have hv := hx (by
    intro j hj
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    change max (D1Num phi weights (D1Target game policyP (1/2) 0) /
        D1Den phi weights policyP uniformB) 0 ≤ steps 0
    rw [targetFirst,numZero,denPositive]
    norm_num [steps])
  rw [cqlValue,trueValue] at hv
  norm_num at hv

end Sub.S9973
