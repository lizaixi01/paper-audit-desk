import Mathlib
import Audit.A10219
import Audit.A10219s26

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s26

open Audit.A10219 Audit.A10219s26

private def bits18 (n : ℕ) : Rows n n ≃ (Fin n × Fin n → Bool) where
  toFun S ij := decide (ij.2 ∈ S ij.1)
  invFun s i := Finset.univ.filter fun j => s (i,j) = true
  left_inv S := by ext;simp
  right_inv s := by funext v;simp

private theorem ind18 (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ)
    (h : P ↔ Q) (w : b = a) : (if P then a else 0) = b * (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [if_pos hp,if_pos (h.mp hp),mul_one,w]
  · rw [if_neg hp,if_neg (mt h.mpr hp),mul_zero]


variable {n r : ℕ}

private theorem mass18 {n : ℕ} (p : ℝ) (S : Rows n n) :
    gridMass p S = bernoulliWeight n p (bits18 n S) := by
  let onesCount (k : ℕ) (s : Fin k × Fin k → Bool) :=
    (Finset.univ.filter fun ij => s ij = true).card
  have ct : onesCount n (bits18 n S) = ∑ i, (S i).card := by
    unfold onesCount
    rw [Finset.card_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp [bits18]
  have h : ∑ i, (n-(S i).card) = n*n - ∑ i, (S i).card := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => by simpa using Finset.card_le_univ (S i))]
    simp
  have e : (Finset.univ.filter fun z => bits18 n S z = false).card = n*n - onesCount n (bits18 n S) := by
    have a := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun z => bits18 n S z = true)
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Bool.not_eq_true] at a
    unfold onesCount
    omega
  unfold gridMass rowMass bernoulliWeight
  rw [e,ct,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,h]
  unfold onesCount at ct
  rw [ct]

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

private theorem coh27 (hn : 0 < n) (hr : 0 < r) (u : ℝ) (V : RMat n r) :
    (∀ i, rowE V i ≤ u * r / n) ↔
      ∀ i, ((n:ℝ)/r)*(∑ j, (V i j)^2) ≤ u := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  apply forall_congr'
  intro i
  unfold rowE
  rw [le_div_iff₀ pn,div_mul_eq_mul_div,div_le_iff₀ pr,mul_comm _ (n:ℝ)]


private abbrev cols (U : RMat n r) := fun (j : Fin r) (i : Fin n) => U i j


private theorem row26 (hn : 0 < n) (V : RMat n r) :
    maxRowSq hn V = sSup (Set.range (rowE V)) := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact Finset.sup'_univ_eq_ciSup (rowE V)

private theorem coh26 (hn : 0 < n) (hr : 0 < r) (u : ℝ) (V : RMat n r) :
    (∀ i, rowE V i ≤ u * r / n) ↔ Audit.A10219s26.coherence hn (cols V) ≤ u := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  change _ ↔ ((n:ℝ)/r) * maxRowSq hn V ≤ u
  rw [row26,div_mul_eq_mul_div,div_le_iff₀ pr,mul_comm (n:ℝ),← le_div_iff₀ pn]
  exact (ciSup_le_iff (Set.finite_range (rowE V)).bddAbove).symm

private theorem proj26 (U V : RMat n r) (A : RMat n n) :
    projT (cols U) (cols V) A = tangentProj U V A := by
  have e (W : RMat n r) : projSpan (cols W) = proj W := by
    ext i j
    simp [proj,Matrix.mul_apply,projSpan,cols]
  simp only [projT,e,tangentProj]

private theorem mat26 (U V : RMat n r) (p : ℝ) (S : Rows n n) :
    alphaMatrix (cols U) (cols V) p (bits18 n S) = hPower U V p S 3 * V := by
  have m (X : RMat n n) : Audit.A10219s26.mask (bits18 n S) X = sampled S X := by
    ext i j
    simp [Audit.A10219s26.mask,bits18,sampled]
  have i : sumOuter (cols U) (cols V) = U * Matrix.transpose V := by
    ext a b
    simp [sumOuter,cols,Matrix.mul_apply]
  have op (X : RMat n n) : opH (cols U) (cols V) p (bits18 n S) X = hOperator U V p S X := by
    simp only [opH,proj26,m,one_div,hOperator]
  have g : h3E (cols U) (cols V) p (bits18 n S) = hPower U V p S 3 := by
    simp only [h3E,op,i]
    rfl
  simp only [alphaMatrix,g]
  rfl

private theorem prob26 (hn : 0 < n) (U V : RMat n r) (p b : ℝ) :
    bernoulliProb n p (fun δ => cNorm hn (alphaMatrix (cols U) (cols V) p δ) ≤ b) =
      gridPr p (fun S => rowSize (hPower U V p S 3 * V) ≤ b) := by
  classical
  unfold bernoulliProb gridPr gridMean
  rw [← Equiv.sum_comp (bits18 n)]
  refine Finset.sum_congr rfl ?_
  intro S _
  apply ind18 _ _ _ _ _ (mass18 p S)
  dsimp only
  rw [mat26,cNorm,row26]
  rfl

theorem solution : Audit.A10219.claim_26 ↔ Audit.A10219s26.claim_1 := by
  have rate (n m : ℕ) : (m:ℝ) / (n:ℝ)^2 = gridRate n n m := by rw [sq,gridRate]
  constructor
  · rintro ⟨C,c,hC,hc,h⟩
    refine ⟨C,c,hC,hc,?_⟩
    intro β hβ
    obtain ⟨A,hA,k⟩ := h β hβ
    refine ⟨A,hA,?_⟩
    intro n r m a u v hn hr hrn hm hmn ha hu hv coh bud
    let U := Matrix.of fun i j => u j i
    let V := Matrix.of fun i j => v j i
    have ok : sampleOK U V m a := ⟨hr,hrn,hrn,(frame27 U).mpr hu,(frame27 V).mpr hv,ha,
        ⟨(coh26 hn hr a U).mpr (max_le_iff.mp coh).1,(coh26 hn hr a V).mpr (max_le_iff.mp coh).2⟩,hm,hmn⟩
    rw [rate]
    have eq := prob26 hn U V (gridRate n n m) (C * Real.sqrt (a*r/n))
    exact (k n r m U V a ok bud).trans_eq eq.symm
  · rintro ⟨C,c,hC,hc,h⟩
    refine ⟨C,c,hC,hc,?_⟩
    intro β hβ
    obtain ⟨A,hA,k⟩ := h β hβ
    refine ⟨A,hA,?_⟩
    intro n r m U V a ok bud
    obtain ⟨hr,hrn,_,hu,hv,ha,⟨cu,cv⟩,hm,hmn⟩ := ok
    have hn := hr.trans_le hrn
    have e := k n r m a (cols U) (cols V) hn hr hrn hm hmn ha ((frame27 U).mp hu) ((frame27 V).mp hv)
      (max_le ((coh26 hn hr a U).mp cu) ((coh26 hn hr a V).mp cv)) bud
    rw [rate,prob26] at e
    exact e

end Sub.S10219s26
