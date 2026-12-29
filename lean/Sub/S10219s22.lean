import Mathlib
import Audit.A10219
import Audit.A10219s22

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s22

open Audit.A10219 Audit.A10219s22
open scoped Matrix.Norms.L2Operator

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
    gridMass p S = bernoulliWeight p (bits18 n S) := by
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

private theorem coh22 (hn : 0 < n) (hr : 0 < r) (u : ℝ) (V : RMat n r) :
    (∀ i, rowE V i ≤ u * r / n) ↔ Audit.A10219s22.coherence (cols V) ≤ u := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  change _ ↔ ((n:ℝ)/r) * sSup (Set.range (rowE V)) ≤ u
  rw [div_mul_eq_mul_div,div_le_iff₀ pr,mul_comm (n:ℝ),← le_div_iff₀ pn]
  exact (ciSup_le_iff (Set.finite_range (rowE V)).bddAbove).symm

private theorem op22 (A : RMat n n) : Audit.A10219s22.spectralNorm A = ‖A‖ := by
  let L := Matrix.toEuclideanCLM (𝕜:=ℝ) (n:=Fin n) A
  let F : Set ℝ := {y | ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ ≤ 1 ∧ y = ‖L v‖}
  have e : Audit.A10219s22.spectralNorm A = sSup F := by
    have h (v : EuclideanSpace ℝ (Fin n)) : ‖v‖ = Real.sqrt (∑ i, (v.ofLp i)^2) := by
      simp [EuclideanSpace.norm_eq]
    unfold Audit.A10219s22.spectralNorm F
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
      exact ⟨v,by rw [h,Real.sqrt_le_one];exact hx,by rw [h];rfl⟩
    · rintro ⟨v,hv,rfl⟩
      rw [h,Real.sqrt_le_one] at hv
      exact ⟨v.ofLp,hv,by rw [h];rfl⟩
  rw [e,Matrix.cstar_norm_def]
  have b : ∀ y ∈ F, y ≤ ‖L‖ := by
    rintro _ ⟨v,hv,rfl⟩
    exact L.unit_le_opNorm v hv
  have z : 0 ∈ F := ⟨0,by simp,by simp⟩
  refine le_antisymm (csSup_le ⟨0,z⟩ b) ?_
  exact ContinuousLinearMap.opNorm_le_of_unit_norm (le_csSup ⟨‖L‖,b⟩ z)
    fun v hv => le_csSup ⟨‖L‖,b⟩ ⟨v,hv.le,rfl⟩

private theorem unit22 (i j : Fin n) : basisMatrix i j = unitEntry i j := by
  ext x y
  by_cases hx : x=i <;> by_cases hy : y=j <;> simp [basisMatrix,unitEntry,hx,hy]

private theorem proj22 (U V : RMat n r) (A : RMat n n) :
    projT (cols U) (cols V) A = tangentProj U V A := by
  have e (W : RMat n r) : projectionMatrix (cols W) = proj W := by
    ext i j
    simp [proj,Matrix.mul_apply,projectionMatrix,cols]
  simp only [projT,e,tangentProj]

private theorem cross22 (U V : RMat n r) (X : RMat n n) (p : ℝ) (S : Rows n n) :
    perturbMatrix (cols U) (cols V) X p (bits18 n S) = crossMatrix U V p S X := by
  have e (a b) : Audit.A10219s22.xi (bits18 n S) p a b = Audit.A10219.xi p S a b := by
    simp [Audit.A10219s22.xi,bernoulliIndicator,bits18,Audit.A10219.xi]
  ext i j
  rw [perturbMatrix,Matrix.sum_apply,Finset.sum_eq_single (i,j)]
  · rw [Matrix.sum_apply,Fintype.sum_prod_type]
    unfold crossMatrix
    rw [Matrix.of_apply]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Prod.mk.injEq,unit22,proj22,e]
    split
    · rfl
    · rw [Matrix.smul_apply]
      simp [unitEntry,matrixInner,pairing]
  · rintro ⟨a,b⟩ _ ne
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro ab _
    split
    · rfl
    · have g : ¬(i=a ∧ j=b) := fun h => ne (Prod.ext h.1.symm h.2.symm)
      rw [Matrix.smul_apply,unit22 a b]
      simp [unitEntry,g]
  · simp

private theorem proba22 (U V : RMat n r) (X : RMat n n) (p u C β : ℝ) :
    probability p (fun δ => (1 / p^2) * Audit.A10219s22.spectralNorm (perturbMatrix (cols U) (cols V) X p δ) ≤
        C * (Real.sqrt (u*r) * β * Real.log n / p) * maxEntryNorm X) =
    gridPr p (fun S => (p⁻¹)^2 * ‖crossMatrix U V p S X‖ ≤
        C * Real.sqrt (u*r) * β * Real.log n / p * maxAbs X) := by
  classical
  unfold probability gridPr gridMean
  rw [← Equiv.sum_comp (bits18 n)]
  refine Finset.sum_congr rfl ?_
  intro S _
  apply ind18 _ _ _ _ _ (mass27 p S)
  dsimp only
  rw [cross22,op22,one_div,inv_pow,← mul_div_assoc,← mul_assoc,← mul_assoc]
  rfl

theorem solution : Audit.A10219.claim_22 ↔ Audit.A10219s22.claim_1 := by
  have rate (n m : ℕ) : sampleProbability n m = gridRate n n m := by rw [sampleProbability,sq,gridRate]
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro β hβ
    obtain ⟨A,hA,k⟩ := h β hβ
    refine ⟨A,hA,?_⟩
    intro n r hr hrn u v hu hv a ha cu cv X m hm hmn
    let U := Matrix.of (fun (i : Fin n) j => u j i)
    let V := Matrix.of (fun (i : Fin n) j => v j i)
    have hn : 0 < n := Nat.lt_of_lt_of_le hr hrn
    have ok : sampleOK U V m a :=
      ⟨hr,hrn,hrn,(frame27 U).mpr hu,(frame27 V).mpr hv,ha,
        ⟨(coh22 hn hr a U).mpr cu,(coh22 hn hr a V).mpr cv⟩,hm,by simpa [sq] using hmn⟩
    dsimp only
    rw [rate]
    intro g
    have eq := proba22 U V X (gridRate n n m) a C β
    exact (k n r m U V X a ok g).trans_eq eq.symm
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro β hβ
    obtain ⟨A,hA,k⟩ := h β hβ
    refine ⟨A,hA,?_⟩
    intro n r m U V X a ok
    obtain ⟨hr,hrn,_,hu,hv,ha,⟨cu,cv⟩,hm,hmn⟩ := ok
    have hn := hr.trans_le hrn
    have e := k n r hr hrn (cols U) (cols V) ((frame27 U).mp hu) ((frame27 V).mp hv)
      a ha ((coh22 hn hr a U).mp cu) ((coh22 hn hr a V).mp cv) X m hm (by simpa [sq] using hmn)
    dsimp only at e
    rw [rate,proba22] at e
    exact e

end Sub.S10219s22
