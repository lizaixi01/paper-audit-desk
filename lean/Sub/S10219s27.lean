import Mathlib
import Audit.A10219
import Audit.A10219s27

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s27

open Audit.A10219 Audit.A10219s27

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

private theorem mass27 (p : ℝ) (S : Rows n n) :
    gridMass p S = bernoulliMass p (bits18 n S) := by
  unfold bernoulliMass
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

private theorem max27 (hn : 0 < n) (H : RMat n n) :
    matrixMaxAbs H = maxAbs H := by
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨⟨a,b,e⟩,h⟩ := peak27 hn hn H
  apply le_antisymm
  · exact ciSup_le fun i => ciSup_le (h i)
  · rw [e]
    exact (le_ciSup (f:=fun j => |H a j|) (Set.finite_range _).bddAbove b).trans
      (le_ciSup (f:=fun i => ⨆ j, |H i j|) (Set.finite_range _).bddAbove a)

private theorem unit27 (V : RMat n r) (a b i : Fin n) (j : Fin r) :
    (unitEntry a b * V) i j = if a=i then V b j else 0 := by
  have m : unitEntry a b = Matrix.single a b (1:ℝ) := by
    ext k l
    simp [unitEntry,Matrix.single_apply,eq_comm]
  rw [m]
  by_cases e : a=i
  · subst i;rw [Matrix.single_mul_apply_same,one_mul,if_pos rfl]
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm e),if_neg e]

private theorem same27 (hn : 0 < n) (hr : 0 < r) (u p : ℝ) (H : RMat n n) (V : RMat n r) :
    eventProbability n r u p H (fun j i => V i j) =
    gridPr p (fun S => Real.sqrt (u/n) ≤ maxAbs (vectored V H p S)) := by
  classical
  unfold eventProbability gridPr gridMean
  rw [← Equiv.sum_comp (bits18 n)]
  apply Finset.sum_congr rfl
  intro S _
  have e (i : Fin n) (j : Fin r) :
      sEntry n r p H (fun j i => V i j) (bits18 n S) i j = vectored V H p S i j := by
    simp only [vectored,Matrix.of_apply,sEntry,centeredIndicator,bits18,Equiv.coe_fn_mk,decide_eq_true_eq,
      xi,unit27]
  have q : exceptionalEvent n r u p H (fun j i => V i j) (bits18 n S) ↔
      Real.sqrt (u/n) ≤ maxAbs (vectored V H p S) := by
    obtain ⟨⟨a,b,d⟩,h⟩ := peak27 hn hr (vectored V H p S)
    simp only [exceptionalEvent,e]
    exact ⟨fun ⟨i,j,g⟩ => g.trans (h i j),fun g => ⟨a,b,g.trans_eq d⟩⟩
  exact ind18 _ _ _ _ q (mass27 p S)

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

private theorem zero27 (hn : 0 < n) (hr : 0 < r) (p u : ℝ) (hp : 0 < p) (hu : 0 < u)
    (H : RMat n n) (V : RMat n r)
    (d : 2*n/(u*p) * (maxAbs H)^2 + 2/(3*p) * Real.sqrt r * maxAbs H = 0) :
    gridPr p (fun S => Real.sqrt (u/n) ≤ maxAbs (vectored V H p S)) = 0 := by
  obtain ⟨⟨a,b,m⟩,g⟩ := peak27 hn hn H
  have h : maxAbs H = 0 := by
    by_contra bad
    have pos : 0 < maxAbs H := lt_of_le_of_ne (by rw [m];positivity) (Ne.symm bad)
    exact (ne_of_gt (by positivity)) d
  have hz (i j) : H i j = 0 := abs_nonpos_iff.mp ((g i j).trans_eq h)
  have e (S) : maxAbs (vectored V H p S) = 0 := by
    obtain ⟨i,j,eq⟩ := (peak27 hn hr (vectored V H p S)).1
    rw [eq]
    simp [vectored,hz]
  have a : 0 < Real.sqrt (u/n) := by positivity
  unfold gridPr gridMean
  exact Finset.sum_eq_zero fun i _ => by simp only [e,if_neg a.not_ge,mul_zero]

theorem solution : Audit.A10219.claim_27 ↔ Audit.A10219s27.claim_1 := by
  have rate (n m : ℕ) : samplingP n m = gridRate n n m := by rw [samplingP,sq,gridRate]
  constructor
  · intro h n r m u H v hn hr hrn hm hmn hu f coh t ht
    let V : RMat n r := Matrix.of fun i j => v j i
    let A : RMat n n := Matrix.of H
    have g : frame V := (frame27 V).mpr f
    have a := (coh27 hn hr u V).mpr coh
    have ok : sampleOK V V m u := ⟨hr,hrn,hrn,g,g,hu,⟨a,a⟩,hm,by simpa [sq] using hmn⟩
    have b := h n r m V V A u ok t ht
    dsimp only at b
    rw [rate]
    change eventProbability n r u _ A (fun j i => V i j) ≤ _
    rw [same27 hn hr,show matrixMaxAbs H = maxAbs A from max27 hn A]
    refine b.trans ?_
    split
    · positivity
    · exact le_rfl
  · intro h n r m U V H u ok t ht
    obtain ⟨hr,hrn,_,_,v,hu,⟨_,e⟩,hm,hmn⟩ := ok
    have hn := hr.trans_le hrn
    have b := h n r m u H (fun j i => V i j) hn hr hrn hm (by simpa [sq] using hmn) hu
      ((frame27 V).mp v) ((coh27 hn hr u V).mp e) t ht
    rw [rate,same27 hn hr,max27 hn H] at b
    dsimp only
    split
    · rename_i d
      exact (zero27 hn hr _ u (by unfold gridRate;positivity) hu H V d).le
    · exact b

end Sub.S10219s27
