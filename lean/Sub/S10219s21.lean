import Mathlib
import Audit.A10219
import Audit.A10219s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s21

open Audit.A10219 Audit.A10219s21

private def bits18 (n : ℕ) : Rows n n ≃ (Fin n → Fin n → Bool) where
  toFun S i j := decide (j ∈ S i)
  invFun s i := Finset.univ.filter fun j => s i j = true
  left_inv S := by ext;simp
  right_inv s := by funext i j;simp

private theorem ind18 (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ)
    (h : P ↔ Q) (w : b = a) : (if P then a else 0) = b * (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [if_pos hp,if_pos (h.mp hp),mul_one,w]
  · rw [if_neg hp,if_neg (mt h.mpr hp),mul_zero]


variable {n r : ℕ}

private theorem mass27 (p : ℝ) (S : Rows n n) :
    gridMass p S = bernoulliWeight n p (bits18 n S) := by
  unfold bernoulliWeight
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [bits18,Equiv.coe_fn_mk,decide_eq_true_eq]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  have a : (Finset.univ.filter fun j => j ∈ S i) = S i := by ext;simp
  have c := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun j => j ∈ S i)
  rw [a,Finset.card_univ,Fintype.card_fin] at c
  rw [a,show (Finset.univ.filter fun j => j ∉ S i).card = n-(S i).card by omega]
  rfl

private theorem frame27 (V : RMat n r) :
    frame V ↔ ∀ j k, (∑ i, V i j * V i k) = if j=k then 1 else 0 := by
  constructor
  · intro h j k
    have e := congrArg (fun M : RMat r r => M j k) h
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using e
  · intro h
    unfold frame
    ext j k
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply] using h j k

private theorem peak27 (hn : 0 < n) (hr : 0 < r) (H : RMat n r) :
    (∃ i j, maxAbs H = |H i j|) ∧ ∀ i j, |H i j| ≤ maxAbs H := by
  let f := fun ij : Fin n × Fin r => |H ij.1 ij.2|
  have ne : (Finset.univ : Finset (Fin n × Fin r)).Nonempty :=
    ⟨(⟨0,hn⟩,⟨0,hr⟩),Finset.mem_univ _⟩
  obtain ⟨⟨a,b⟩,_,h⟩ := Finset.exists_max_image _ f ne
  have e : maxAbs H = |H a b| := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨a,b,rfl⟩,?_⟩
    rintro _ ⟨i,j,rfl⟩
    exact h (i,j) (Finset.mem_univ _)
  exact ⟨⟨a,b,e⟩,fun i j => by rw [e];exact h (i,j) (Finset.mem_univ _)⟩


private abbrev cols (U : RMat n r) := fun (j : Fin r) (i : Fin n) => U i j

private theorem unit21 (i j : Fin n) : basisMat n i j = unitEntry i j := by
  ext x y
  by_cases hx : x=i <;> by_cases hy : y=j <;> simp [basisMat,unitEntry,hx,hy]

private theorem proj21 (U V : RMat n r) (A : RMat n n) :
    projT n r (cols U) (cols V) A = tangentProj U V A := by
  have e (W : RMat n r) : projSpan n r (cols W) = proj W := by
    ext i j
    simp [proj,Matrix.mul_apply,projSpan,cols]
  simp only [projT,e,tangentProj]

private theorem max21 (hn : 0 < n) (H : RMat n n) :
    maxEntryAbs n H = maxAbs H := by
  obtain ⟨⟨a,b,e⟩,h⟩ := peak27 hn hn H
  rw [maxEntryAbs,dif_pos hn]
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun ij _ => h ij.1 ij.2
  · rw [e]
    exact Finset.le_sup' (fun ij : Fin n × Fin n => |H ij.1 ij.2|) (Finset.mem_univ (a,b))

private theorem mat21 (U V : RMat n r) (p : ℝ) (S : Rows n n) (X : RMat n n) :
    Q n r (cols U) (cols V) p (bits18 n S) X = qMatrix U V p S X := by
  ext i j
  simp only [Q,qMatrix,Matrix.of_apply,unit21,proj21,Prod.mk.injEq,ne_eq,ite_not,
    bits18,Equiv.coe_fn_mk,decide_eq_true_eq,xi,pairing,frobInner]

private theorem tail21 (hn : 0 < n) (U V : RMat n r) (u p : ℝ) (X : RMat n n) (t : ℝ) :
    bernsteinTail n r (cols U) (cols V) u p X t =
      gridPr p (fun S => t * Real.sqrt (u*r/(n*p)) * maxAbs X < maxAbs (qMatrix U V p S X)) := by
  classical
  unfold bernsteinTail bernoulliProb gridPr gridMean
  rw [← Equiv.sum_comp (bits18 n)]
  refine Finset.sum_congr rfl ?_
  intro S _
  apply ind18 _ _ _ _ _ (mass27 p S)
  simp only [max21 hn,mat21,bernsteinScale,gt_iff_lt]

private theorem common21 (hn : 0 < n) (D t : ℝ) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (h : D ^ 2 * t ^ 2 ≤ 9/4) : qBound n D t ≤ 2 * Real.exp (Real.log n * 2 - t^2/3) := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have b : D*t ≤ 3/2 := by nlinarith [show (D*t)^2 ≤ 9/4 by rw [mul_pow]; exact h]
  have pos : 0 < 2 + 2/3 * D * t := by positivity
  have v : 2 + 2/3 * D * t ≤ 3 := by linarith
  have den := div_le_div_of_nonneg_left (sq_nonneg t) pos v
  have eq : (n:ℝ)^2 = Real.exp (Real.log n * 2) := by
    rw [mul_two,Real.exp_add,Real.exp_log pn,sq]
  rw [qBound,eq,mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by rw [neg_div]; linarith)) (by norm_num)

private theorem budget21 (u p z : ℝ) (hu : 0 < u) (hp : 0 < (n:ℝ)*p) (h : (4/9)*z*u*r ≤ n*p) :
    Real.sqrt (u*r/(n*p))^2 * z ≤ 9/4 := by
  rw [Real.sq_sqrt (by positivity),div_mul_eq_mul_div,div_le_iff₀ hp]
  linarith

private theorem beta21 (hn : 0 < n) (u p β : ℝ) (hu : 0 < u)
    (hp : 0 < (n:ℝ)*p) (hb : 0 < β) (h : 4*β/3 * u * r * Real.log n ≤ n*p) :
    qBound n (Real.sqrt (u*r/(n*p))) (Real.sqrt (3*β*Real.log n)) ≤ 2*(n:ℝ)^(2-β) := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have lg := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have e := Real.sq_sqrt (show 0 ≤ 3*β*Real.log n by positivity)
  refine (common21 hn _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_).trans ?_
  · rw [e]
    exact budget21 _ _ _ hu hp (by linarith)
  · rw [e,Real.rpow_def_of_pos pn]
    exact le_of_eq (by congr 2;ring)

private theorem beta21' (hn : 0 < n) (u p β : ℝ) (hu : 0 < u)
    (hp : 0 < (n:ℝ)*p) (hb : 2 < β) (h : 8*β/3 * u * r * Real.log n ≤ n*p)
    (ht : 0 < Real.sqrt (6*β*Real.log n)) :
    qBound n (Real.sqrt (u*r/(n*p))) (Real.sqrt (6*β*Real.log n)) < 2*(n:ℝ)^(-β) := by
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have h0 := Real.sqrt_pos.mp ht
  have lg : 0 < Real.log n := pos_of_mul_pos_right h0 (by linarith)
  have e := Real.sq_sqrt h0.le
  apply lt_of_le_of_lt (common21 hn _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_)
  · rw [e,Real.rpow_def_of_pos pn]
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) (by norm_num)
  · rw [e]
    exact budget21 _ _ _ hu hp (by linarith)

theorem solution : Audit.A10219.claim_21 ↔ Audit.A10219s21.claim_1 := by
  have rate (n m : ℕ) : (m:ℝ)/(n:ℝ)^2 = gridRate n n m := by rw [sq,gridRate]
  constructor
  · intro h n r hn hr hrn u v hu hv a ha cu cv m hm hmn X
    let U := Matrix.of fun i j => u j i
    let V := Matrix.of fun i j => v j i
    rw [sq] at hmn
    have ok : sampleOK U V m a := ⟨hr,hrn,hrn,(frame27 U).mpr hu,(frame27 V).mpr hv,ha,⟨cu,cv⟩,hm,hmn⟩
    have g := h n r m U V X a ok
    have te := tail21 hn U V a (gridRate n n m) X
    have eu : u = cols U := rfl
    have ev : v = cols V := rfl
    dsimp only
    rw [rate]
    simp only [eu,ev,te,bernsteinScale,← neg_div]
    exact ⟨g.1,fun β hb b => (g.2.1 β hb b).1.trans (g.2.1 β hb b).2,
      fun β hb b => (g.2.2 β hb b).1⟩
  · intro h n r m U V X a ok
    obtain ⟨hr,hrn,_,hu,hv,ha,⟨cu,cv⟩,hm,hmn⟩ := ok
    have hn := hr.trans_le hrn
    rw [← sq] at hmn
    have g := h n r hn hr hrn (cols U) (cols V) ((frame27 U).mp hu) ((frame27 V).mp hv) a ha cu cv m hm hmn X
    dsimp only at g ⊢
    rw [rate] at g
    simp only [tail21 hn,bernsteinScale,← neg_div] at g
    have hp : 0 < (n:ℝ) * gridRate n n m := by unfold gridRate; positivity
    refine ⟨g.1,?_,?_⟩
    · intro β hb b
      refine ⟨?_,beta21 hn _ _ β ha hp hb b⟩
      by_cases ht : 0 < Real.sqrt (3*β*Real.log n)
      · exact g.1 _ ht
      · have e := le_antisymm (not_lt.mp ht) (Real.sqrt_nonneg _)
        have hnlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
        have z : Real.log n = 0 := by
          by_contra ne
          have ln := lt_of_le_of_ne hnlog (Ne.symm ne)
          exact ht (by positivity)
        have one := Real.exp_log (show (0:ℝ) < n by exact_mod_cast hn)
        rw [z,Real.exp_zero] at one
        exact (g.2.1 β hb b).trans (by rw [qBound,e,← one]; simp)
    · intro β hb b
      exact ⟨g.2.2 β hb b,beta21' hn _ _ β ha hp hb b⟩

end Sub.S10219s21
