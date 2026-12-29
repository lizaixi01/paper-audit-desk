import Mathlib
import Audit.A10219
import Audit.A10219s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s25

open Audit.A10219 Audit.A10219s25

private def bits18 (n : ℕ) : Rows n n ≃ (Fin n × Fin n → Bool) where
  toFun S ij := decide (ij.2 ∈ S ij.1)
  invFun s i := Finset.univ.filter fun j => s (i,j) = true
  left_inv S := by ext;simp
  right_inv s := by funext v;simp

variable {n r : ℕ}

private theorem mass27 (p : ℝ) (S : Rows n n) :
    gridMass p S = bernoulliWeight p (bits18 n S) := by
  unfold bernoulliWeight
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [bits18,Equiv.coe_fn_mk,decide_eq_true_eq]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  have a : (Finset.univ.filter fun j => j ∈ S i) = S i := by ext;simp
  have c := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun j => j ∈ S i)
  rw [a,Finset.card_univ,Fintype.card_fin] at c
  rw [a,show (Finset.univ.filter fun j => j ∉ S i).card = n-(S i).card by omega]
  rfl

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


private theorem coh25 (hn : 0 < n) (hr : 0 < r) (u : ℝ) (V : RMat n r) :
    (∀ i, rowE V i ≤ u * r / n) ↔ Audit.A10219s25.coherence n r (orthProj V) ≤ u := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pr : 0 < (r:ℝ) := by exact_mod_cast hr
  have e : maxDiag (orthProj V) = ⨆ i, rowE V i := by
    have ee : (fun i => (orthProj V) i i) = rowE V := by
      ext i
      simp [orthProj,Matrix.mul_apply,rowE,sq]
    unfold maxDiag
    rw [ee]
    rfl
  rw [Audit.A10219s25.coherence,e,div_mul_eq_mul_div,div_le_iff₀ pr,mul_comm (n:ℝ),← le_div_iff₀ pn]
  exact (ciSup_le_iff (Set.finite_range (rowE V)).bddAbove).symm

private theorem norm25 (B : RMat n n) : nu B = fNorm B := by
  unfold nu fNorm factorCosts
  congr 1
  ext y
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨k,X,Y,e,h⟩
    exact ⟨k,X,Y,e.symm,h⟩
  · rintro ⟨k,X,Y,e,h⟩
    exact ⟨k,X,Y,e.symm,h⟩

private theorem cube25 (U V : RMat n r) (p : ℝ) (S : Rows n n) :
    hCube (bits18 n S) p U V = hPower U V p S 3 := by
  have m (X : RMat n n) : Audit.A10219s25.mask (bits18 n S) X = sampled S X := by
    ext i j
    simp [Audit.A10219s25.mask,bits18,sampled]
  have op (X : RMat n n) : hOp (bits18 n S) p U V X = hOperator U V p S X := by
    rw [hOp,m]
    rfl
  simp only [hCube,op]
  rfl

private theorem prob25 (U V : RMat n r) (p b : ℝ) :
    bernoulliProb p (fun δ => nu (hCube δ p U V) ≤ b) =
      gridPr p (fun S => fNorm (hPower U V p S 3) ≤ b) := by
  classical
  unfold bernoulliProb gridPr gridMean
  rw [← Equiv.sum_comp (bits18 n)]
  refine Finset.sum_congr rfl ?_
  intro S _
  simp only [mass27,norm25,cube25]

theorem solution : Audit.A10219.claim_25 ↔ Audit.A10219s25.claim_1 := by
  have rate (n m : ℕ) : bernoulliParameter n m = gridRate n n m := by
    rw [bernoulliParameter,sq,gridRate]
  constructor
  · rintro ⟨C,c,hC,hc,h⟩
    refine ⟨C,c,hC,hc,?_⟩
    intro β hβ
    obtain ⟨A,hA,k⟩ := h β hβ
    refine ⟨A,hA,?_⟩
    intro n r hn hr hrn m hm hmn U V hu hv a b ha _ coh _ bud
    rw [sq] at hmn
    have ok : sampleOK U V m a := ⟨hr,hrn,hrn,hu,hv,ha,
        ⟨(coh25 hn hr a U).mpr (max_le_iff.mp coh).1,(coh25 hn hr a V).mpr (max_le_iff.mp coh).2⟩,hm,hmn⟩
    rw [rate,prob25]
    exact k n r m U V a ok bud
  · rintro ⟨C,c,hC,hc,h⟩
    refine ⟨C,c,hC,hc,?_⟩
    intro β hβ
    obtain ⟨A,hA,k⟩ := h β hβ
    refine ⟨A,hA,?_⟩
    intro n r m U V a ok bud
    rcases ok with ⟨hr,hrn,_,hu,hv,ha,⟨haU,haV⟩,hm,hmn⟩
    have hn := lt_of_lt_of_le hr hrn
    have coh := max_le ((coh25 hn hr a U).mp haU) ((coh25 hn hr a V).mp haV)
    let d := Real.sqrt ((r:ℝ)/(n:ℝ)^2)
    have hd : 0 < d := by unfold d; positivity
    let b := max 1 (maxAbs (eMatrix U V) / d)
    have e (i j : Fin n) : |eMatrix U V i j| ≤ b * d := by
      refine ((peak27 hn hn _).2 i j).trans ?_
      exact (div_le_iff₀ hd).mp (le_max_right _ _)
    rw [← sq] at hmn
    have t := k n r hn hr hrn m hm hmn U V hu hv a b ha (le_max_left _ _) coh e bud
    rw [rate,prob25] at t
    exact t

end Sub.S10219s25
