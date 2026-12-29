import Mathlib
import Audit.A10219
import Audit.A10219s8

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s8

open Audit.A10219 Audit.A10219s8

private def bits18 (m n : ℕ) : Rows m n ≃ (Fin m × Fin n → Bool) where
  toFun S ij := decide (ij.2 ∈ S ij.1)
  invFun s i := Finset.univ.filter fun j => s (i,j) = true
  left_inv S := by ext;simp
  right_inv s := by funext v;simp

private theorem ind18 (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ)
    (h : P ↔ Q) (w : b = a) : (if P then a else 0) = b * (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [if_pos hp,if_pos (h.mp hp),mul_one,w]
  · rw [if_neg hp,if_neg (mt h.mpr hp),mul_zero]


variable {m n r : ℕ}


private theorem mass8 (p : ℝ) (S : Rows m n) :
    gridMass p S = p ^ trueCount (bits18 m n S) * (1-p) ^ (m*n - trueCount (bits18 m n S)) := by
  have ct : trueCount (bits18 m n S) = ∑ i, (S i).card := by
    unfold trueCount
    rw [Finset.card_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.card_filter]
    congr 1
    ext j
    simp [bits18]
  have h : ∑ i, (n-(S i).card) = m*n - ∑ i, (S i).card := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => by simpa using Finset.card_le_univ (S i))]
    simp
  unfold gridMass rowMass
  rw [ct,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,h]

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


private theorem rank8 (U : RMat n r) (h : frame U) : r ≤ n := by
  have e := (Matrix.rank_mul_le_right (Matrix.transpose U) U).trans (Matrix.rank_le_card_height U)
  unfold frame at h
  simpa only [h,Matrix.rank_one,Fintype.card_fin] using e

private abbrev cols (U : RMat n r) := fun (j : Fin r) (i : Fin n) => U i j

private theorem coh8 (hn : 0 < n) (hr : 0 < r) (u : ℝ) (V : RMat n r) :
    (∀ i, rowE V i ≤ u*r/n) ↔ Audit.A10219s8.coherence (cols V) ≤ u := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  change _ ↔ ((n:ℝ)/r) * (⨆ i, rowE V i) ≤ u
  rw [div_mul_eq_mul_div,div_le_iff₀ pr,mul_comm (n:ℝ),← le_div_iff₀ pn]
  exact (ciSup_le_iff (Set.finite_range (rowE V)).bddAbove).symm

private theorem norm8 (X : RMat m n) : frobeniusNorm X = frob X := by
  simp only [frobeniusNorm,frob,energy,pairing,sq]

private theorem op8 (U : RMat m r) (V : RMat n r) (p : ℝ) (S : Rows m n) :
    operatorNorm (sampledProjectedOperator (projectionMatrix (cols U)) (projectionMatrix (cols V))
      (bits18 m n S) p) = hsOp (devOp U V p S) := by
  have pr {a : ℕ} (W : RMat a r) : projectionMatrix (cols W) = proj W := by
    ext i j
    simp [projectionMatrix,proj,cols,Matrix.mul_apply]
  have mm (A : RMat m n) : Audit.A10219s8.mask (bits18 m n S) A = sampled S A := by
    ext i j
    simp [Audit.A10219s8.mask,bits18,sampled]
  simp only [operatorNorm,hsOp,norm8,sampledProjectedOperator,pr,mm,devOp,tangentProj,projectionT]

private theorem prob8 (U : RMat m r) (V : RMat n r) (p t : ℝ) :
    bernoulliProbability m n p (fun δ => p⁻¹ * operatorNorm (sampledProjectedOperator
      (projectionMatrix (cols U)) (projectionMatrix (cols V)) δ p) ≤ t) =
      gridPr p (fun S => p⁻¹ * hsOp (devOp U V p S) ≤ t) := by
  classical
  unfold bernoulliProbability gridPr gridMean
  rw [← Equiv.sum_comp (bits18 m n)]
  refine Finset.sum_congr rfl ?_
  intro S _
  apply ind18 _ _ _ _ _ (mass8 p S)
  simp only [op8]

theorem solution : Audit.A10219.claim_8 ↔ Audit.A10219s8.claim_1 := by
  constructor
  · rintro ⟨C,hC,k⟩
    refine ⟨C,hC,?_⟩
    intro β hβ a b r m ha hb hr hm hmn x hx u v hu hv coh
    dsimp only
    intro bd
    let U := Matrix.of fun i j => u j i
    let V := Matrix.of fun i j => v j i
    have fu := (frame27 U).mpr hu
    have fv := (frame27 V).mpr hv
    have ok : sampleOK U V m x := ⟨hr,rank8 U fu,rank8 V fv,fu,fv,hx,
      ⟨(coh8 ha hr x U).mpr (max_le_iff.mp coh).1,(coh8 hb hr x V).mpr (max_le_iff.mp coh).2⟩,hm,hmn⟩
    have e := prob8 U V (gridRate a b m) (C * radSize x (max a b) r m β)
    exact (k a b r m U V x β ok hβ bd).trans_eq e.symm
  · rintro ⟨C,hC,k⟩
    refine ⟨C,hC,?_⟩
    intro a b r m U V x β ok hβ
    dsimp only
    intro bd
    rcases ok with ⟨hr,hra,hrb,hu,hv,hx,⟨cu,cv⟩,hm,hmn⟩
    have ha := hr.trans_le hra
    have hb := hr.trans_le hrb
    have g := k β hβ a b r m ha hb hr hm hmn x hx (cols U) (cols V)
      ((frame27 U).mp hu) ((frame27 V).mp hv)
      (max_le ((coh8 ha hr x U).mp cu) ((coh8 hb hr x V).mp cv)) bd
    rw [prob8] at g
    exact g

end Sub.S10219s8
