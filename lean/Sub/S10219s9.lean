import Mathlib
import Audit.A10219
import Audit.A10219s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10219s9

open Audit.A10219 Audit.A10219s9 Matrix

variable {n m r : ℕ}

private theorem pr9 (U : RMat n r) (hu : frame U) : IsOrthProjRank (proj U) r := by
  unfold frame at hu
  refine ⟨by simp [proj],?_,?_⟩
  · unfold proj
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U Uᵀ U,hu,Matrix.mul_one]
  · change (U * Uᵀ).trace = _
    rw [Matrix.trace_mul_comm,hu,Matrix.trace_one,Fintype.card_fin]

private theorem diag9 (P : RMat n n) (hs : Pᵀ = P) (he : P * P = P) :
    ∃ d, ∃ U : RMat n d, frame U ∧ proj U = P := by
  classical
  have ha : P.IsHermitian := by
    rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hs
  let F := Unitary.conjStarAlgAut ℝ (RMat n n) ha.eigenvectorUnitary
  let vals : Fin n → ℝ := RCLike.ofReal ∘ ha.eigenvalues
  let W : RMat n n := ha.eigenvectorUnitary
  have wf : Wᵀ * W = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
    exact ha.eigenvectorUnitary.property.1
  have key : P = F (diagonal vals) := ha.spectral_theorem
  have dd : diagonal vals * diagonal vals = diagonal vals := by
    exact F.injective ((map_mul F _ _).trans (by rw [← key,he];exact key))
  rw [diagonal_mul_diagonal] at dd
  have eqv (i : Fin n) : vals i = 1 ∨ vals i = 0 := by
    have e := congrFun (Matrix.diagonal_injective dd) i
    have e' : vals i * (vals i - 1) = 0 := by linarith
    exact (mul_eq_zero.mp e').symm.imp_left sub_eq_zero.mp
  let good (i : Fin n) := vals i = 1
  let I := {i // good i}
  let e := (Fintype.equivFin I).symm
  let U : RMat n (Fintype.card I) := Matrix.of fun i j => W i (e j)
  refine ⟨_,U,?_,?_⟩
  · unfold frame
    ext i j
    have h := congrArg (fun M : RMat n n => M (e i) (e j)) wf
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,U,Matrix.of_apply,
      Subtype.val_inj,e.injective.eq_iff] using h
  · have dec : P = W * diagonal vals * Wᵀ := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
      exact ha.spectral_theorem
    rw [dec]
    ext a b
    unfold proj
    rw [Matrix.mul_apply,Matrix.mul_apply]
    simp only [U,Matrix.of_apply,Matrix.transpose_apply,Matrix.mul_diagonal]
    let f (i : Fin n) := W a i * W b i
    have ee : ∑ j, W a (e j) * W b (e j) = ∑ i : I, f i :=
      Equiv.sum_comp e (fun i => f i)
    rw [ee]
    have splitSum := Fintype.sum_subtype_add_sum_subtype good (fun i => W a i * vals i * W b i)
    rw [← splitSum]
    have van : ∑ i : {i // ¬ good i}, W a i * vals i * W b i = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [(eqv i).resolve_left i.property]
    rw [van,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    simp [f,show vals i = 1 from i.property]

private theorem frame9 (P : RMat n n) (r : ℕ) (hp : IsOrthProjRank P r) :
    ∃ U : RMat n r, frame U ∧ proj U = P := by
  obtain ⟨d,U,hu,rfl⟩ := diag9 P hp.1 hp.2.1
  have e : (d:ℝ) = r := (pr9 U hu).2.2.symm.trans hp.2.2
  have dr : d = r := by exact_mod_cast e
  subst r
  exact ⟨U,hu,rfl⟩


private theorem adj9 (U : RMat m r) (V : RMat n r) (Y X : RMat m n) :
    pairing (tangentProj U V Y) X = pairing Y (tangentProj U V X) := by
  have pt (A B : RMat m n) : pairing A B = (A * Bᵀ).trace := by
    simp [pairing,Matrix.trace,Matrix.mul_apply]
  have su : (proj U)ᵀ = proj U := by simp [proj]
  have sv : (proj V)ᵀ = proj V := by simp [proj]
  rw [pt,pt]
  simp only [tangentProj,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_mul,su,sv,
    Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.trace_add,Matrix.trace_sub]
  have e (W : RMat n m) : (proj U * Y * W).trace = (Y * W * proj U).trace := by
    rw [Matrix.mul_assoc,Matrix.trace_mul_comm]
  rw [e,Matrix.mul_assoc (proj U * Y) (proj V),e]
  simp only [Matrix.mul_assoc]

private theorem proj9 (U : RMat m r) (V : RMat n r) (hu : frame U) (hv : frame V) (X : RMat m n) :
    tangentProj U V (tangentProj U V X) = tangentProj U V X := by
  have h (Y : RMat m n) : proj U * (proj U * Y) = proj U * Y := by
    rw [← Matrix.mul_assoc,(pr9 U hu).2.1]
  have l : proj U * tangentProj U V X = proj U * X := by
    simp only [tangentProj,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_assoc,h,add_sub_cancel_right]
  have s : tangentProj U V X * proj V = X * proj V := by
    simp only [tangentProj,Matrix.sub_mul,Matrix.add_mul,Matrix.mul_assoc,(pr9 V hv).2.1]
    abel
  rw [tangentProj,l,s]
  rfl

private theorem tensor9 (U : RMat m r) (V : RMat n r) (hu : frame U) (hv : frame V)
    (p : ℝ) (S : Rows m n) :
    tensorDev U V p S = devOp U V p S := by
  funext X
  let T := tangentProj U V
  have co (i : Fin m) (j : Fin n) :
      pairing (tangentProj U V (unitEntry i j)) X = T X i j := by
    rw [adj9]
    simp [pairing,unitEntry,ite_mul,ite_and,T]
  let a := fun i j => xi p S i j * T X i j
  have e : (∑ i, ∑ j, a i j • unitEntry i j) = sampled S (T X) - p • T X := by
    ext k l
    simp [Matrix.sum_apply,unitEntry,ite_and,smul_eq_mul,a,xi,sampled]
    split <;> ring
  have l (Y Z : RMat m n) :
      T (Y - p • Z) = T Y - p • T Z := by
    simp only [T,tangentProj,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      smul_sub,smul_add]
    abel
  calc
    tensorDev U V p S X = ∑ i, ∑ j, a i j • T (unitEntry i j) := by
      simp only [tensorDev,co,a,T]
    _ = T (∑ i, ∑ j, a i j • unitEntry i j) := by
      simp only [T,tangentProj,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_smul,Matrix.smul_mul,
        smul_sub,smul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    _ = devOp U V p S X := by
      rw [e,l]
      simp only [T,proj9 U V hu hv,devOp]

private def bits18 (m n : ℕ) : Rows m n ≃ (Fin m → Fin n → Bool) where
  toFun S i j := decide (j ∈ S i)
  invFun s i := Finset.univ.filter fun j => s i j = true
  left_inv S := by ext;simp
  right_inv s := by funext i j;simp

private theorem ind18 (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ)
    (h : P ↔ Q) (w : b = a) : (if P then a else 0) = b * (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [if_pos hp,if_pos (h.mp hp),mul_one,w]
  · rw [if_neg hp,if_neg (mt h.mpr hp),mul_zero]




private theorem mass27 (p : ℝ) (S : Rows m n) :
    gridMass p S = bernWeight m n p (bits18 m n S) := by
  unfold bernWeight
  refine Finset.prod_congr rfl ?_
  intro i _
  simp only [bits18,Equiv.coe_fn_mk,decide_eq_true_eq]
  rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
  have a : (Finset.univ.filter fun j => j ∈ S i) = S i := by ext;simp
  have c := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun j => j ∈ S i)
  rw [a,Finset.card_univ,Fintype.card_fin] at c
  rw [a,show (Finset.univ.filter fun j => j ∉ S i).card = n-(S i).card by omega]
  rfl

private theorem rank8 (U : RMat n r) (h : frame U) : r ≤ n := by
  have e := (Matrix.rank_mul_le_right (Matrix.transpose U) U).trans (Matrix.rank_le_card_height U)
  unfold frame at h
  simpa only [h,Matrix.rank_one,Fintype.card_fin] using e


private theorem norm9 (X : RMat m n) : frobNorm X = frob X := by
  simp only [frobNorm,frob,energy,pairing,sq]

private theorem bound9 (X : RMat m n) : frobNorm X ^ 2 = energy X := by
  rw [frobNorm,Real.sq_sqrt (by positivity)]
  simp only [sq,energy,pairing]

private noncomputable def Z (U : RMat m r) (V : RMat n r) (p : ℝ) (S : Rows m n) :=
  p⁻¹ * hsOp (tensorDev U V p S)

private theorem Z9 (U : RMat m r) (V : RMat n r) (hu : frame U) (hv : frame V)
    (p : ℝ) (S : Rows m n) :
    Zval (proj U) (proj V) p (bits18 m n S) = Z U V p S := by
  have mm (A : RMat m n) : projOmega (bits18 m n S) A = sampled S A := by
    ext i j
    simp [projOmega,bits18,sampled]
  rw [Z,tensor9 U V hu hv]
  simp only [Zval,operatorNorm,hsOp,norm9,residualOperator,mm,devOp,tangentProj,projT,one_div]

private theorem E9 (U : RMat m r) (V : RMat n r) (hu : frame U) (hv : frame V) (p : ℝ) :
    bernExpect m n p (Zval (proj U) (proj V) p) = gridMean p (Z U V p) := by
  unfold bernExpect gridMean
  rw [← Equiv.sum_comp (bits18 m n)]
  simp only [mass27,Z9 U V hu hv]

private theorem prob9 (U : RMat m r) (V : RMat n r) (hu : frame U) (hv : frame V) (p e t : ℝ) :
    bernProb m n p (fun δ => |Zval (proj U) (proj V) p δ - e| > t) =
      gridPr p (fun S => t < |Z U V p S - e|) := by
  classical
  unfold bernProb gridPr gridMean
  rw [← Equiv.sum_comp (bits18 m n)]
  refine Finset.sum_congr rfl ?_
  intro S _
  apply ind18 _ _ _ _ _ (mass27 p S)
  simp only [Z9 U V hu hv,gt_iff_lt]


theorem solution : Audit.A10219.claim_9 ↔ Audit.A10219s9.claim_1 := by
  constructor
  · rintro ⟨C,γ,hC,hγ,k⟩
    refine ⟨C,hC,γ,hγ,?_⟩
    intro a b d q u P Q
    dsimp only
    intro ha hb hd hq hqn hu hP hQ he
    obtain ⟨U,hU,rfl⟩ := frame9 P d hP
    obtain ⟨V,hV,rfl⟩ := frame9 Q d hQ
    simp only [bound9] at he
    have g := k a b d q U V u hd (rank8 U hU) (rank8 V hV) hU hV hu hq hqn he
    dsimp only [radSize] at g
    simp only [one_mul,neg_mul] at g
    rw [E9 U V hU hV]
    refine ⟨g.2.1,?_⟩
    intro h t ht
    rw [prob9 U V hU hV]
    exact g.2.2 h t ht
  · rintro ⟨C,hC,γ,hγ,k⟩
    refine ⟨C,γ,hC,hγ,?_⟩
    intro a b d q U V u hd hda hdb hU hV hu hq hqn
    dsimp only
    intro he
    have hen (i : Fin a) (j : Fin b) :
        frobNorm (projT (proj U) (proj V) (eab i j)) ^ 2 ≤ 2*u*d/(max a b : ℕ) := by
      rw [bound9]
      exact he i j
    have g := k a b d q u (proj U) (proj V) (hd.trans_le hda) (hd.trans_le hdb)
      hd hq hqn hu (pr9 U hU) (pr9 V hV) hen
    rw [E9 U V hU hV] at g
    simp only [radSize,one_mul,neg_mul]
    refine ⟨fun S => by rw [tensor9 U V hU hV],g.1,?_⟩
    intro h t ht
    have f := g.2 h t ht
    rw [prob9 U V hU hV] at f
    exact f

end Sub.S10219s9
