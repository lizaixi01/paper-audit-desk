import Mathlib
import Audit.A2887
import Audit.A2887s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2887s2

open Audit.A2887 Finset
variable {d n : ℕ} {lam : YoungDiag d n} {f : ℕ → ℕ}

private theorem offsetVal (hf : ∀ i : Fin d, lam.rows i = f i.val) (i : Fin d) :
    rowOffset lam i = ∑ j ∈ range i.val, f j := by
  unfold rowOffset
  refine sum_bij (fun j _ => j.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ (fun a _ => hf a)
  · intro j hj
    exact mem_range.mpr (Fin.lt_def.mp (mem_filter.mp hj).2)
  intro j hj
  have h := mem_range.mp hj
  exact ⟨⟨j,lt_trans h i.isLt⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

private theorem lenVal (hf : ∀ i : Fin d, lam.rows i = f i.val) (c : ℕ) :
    colLen lam c = Audit.A2887s2.colLen d f c := by
  unfold colLen Audit.A2887s2.colLen
  refine card_bij (fun i _ => i.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt, (hf i) ▸ (mem_filter.mp hi).2⟩
  intro j hj
  obtain ⟨h,hc⟩ := mem_filter.mp hj
  let i : Fin d := ⟨j,mem_range.mp h⟩
  exact ⟨i,mem_filter.mpr ⟨mem_univ _, by rw [hf];exact hc⟩,rfl⟩

private theorem boxVal (hf : ∀ i : Fin d, lam.rows i = f i.val)
    (b : Σ i : Fin d, Fin (lam.rows i)) :
    (boxEquiv lam b).val = Audit.A2887s2.boxIndex f b.1.val b.2.val := by
  change rowOffset lam b.1 + b.2.val = _
  rw [offsetVal hf];rfl

private theorem boxColumn (a : Fin d) (b : Fin (lam.rows a)) :
    boxCol lam (boxEquiv lam ⟨a,b⟩) = b.val := by
  rw [boxCol,Equiv.symm_apply_apply]

private theorem subgroupVal (hf : ∀ i : Fin d, lam.rows i = f i.val)
    (τ : Equiv.Perm (Fin n)) :
    τ ∈ Audit.A2887s2.colSubgroup d n f ↔ τ ∈ colSubgroup lam := by
  unfold Audit.A2887s2.colSubgroup
  rw [@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _]
  simp only [mem_univ,true_and]
  change _ ↔ ∀ k, boxCol lam (τ k) = boxCol lam k
  constructor
  · intro h k
    obtain ⟨⟨i,j⟩,rfl⟩ := (boxEquiv lam).surjective k
    obtain ⟨r,hr,hj,hlt,e⟩ := h i.val i.isLt j.val ((hf i) ▸ j.isLt)
    let a : Fin d := ⟨r,hr⟩
    let b : Fin (lam.rows a) := ⟨j.val,by rw [hf a];exact hj⟩
    have t : τ (boxEquiv lam ⟨i,j⟩) = boxEquiv lam ⟨a,b⟩ := by
      have step : boxEquiv lam ⟨i,j⟩ = ⟨Audit.A2887s2.boxIndex f i.val j.val,hlt⟩ :=
        Fin.ext (boxVal hf _)
      rw [step]
      apply Fin.ext
      rw [boxVal hf]
      exact e
    rw [t,boxColumn,boxColumn]
  · intro h i hi c hc
    let a : Fin d := ⟨i,hi⟩
    let b : Fin (lam.rows a) := ⟨c,by rw [hf];exact hc⟩
    let k := boxEquiv lam ⟨a,b⟩
    obtain ⟨⟨j,l⟩,ht⟩ := (boxEquiv lam).surjective (τ k)
    have he : l.val = c := by
      rw [← boxColumn,ht,h]
      exact boxColumn a b
    have hx : k.val = Audit.A2887s2.boxIndex f i c := boxVal hf _
    refine ⟨j.val,j.isLt,by rw [← he,← hf];exact l.isLt,by rw [← hx];exact k.isLt,?_⟩
    convert (congrArg Fin.val ht.symm).trans (boxVal hf ⟨j,l⟩) using 1
    · congr 2
      exact Fin.ext hx.symm
    · simp [he]

private theorem basisVal (a : Fin n → Fin d) :
    basisVec a = Audit.A2887s2.basisVec a := by
  apply PiLp.ext
  intro i
  exact PiLp.single_apply 2 ℂ a 1 i

private theorem tensorVal (U : Matrix (Fin d) (Fin d) ℂ) (v : TensorSpace d n) :
    tensorPowOp U v = Audit.A2887s2.tensorPow U n v := rfl

private theorem actionVal (hf : ∀ i : Fin d, lam.rows i = f i.val) (v : TensorSpace d n) :
    qOp lam v = Audit.A2887s2.qAction f v := by
  rw [qOp,LinearMap.sum_apply]
  apply PiLp.ext
  intro a
  let p := PiLp.projₗ (𝕜 := ℂ) 2 (fun _ : Fin n → Fin d => ℂ) a
  change p (∑ τ : colSubgroup lam, (((Equiv.Perm.sign τ.val : ℤ) : ℂ) • tildePi τ.val) v) =
    ∑ τ ∈ Audit.A2887s2.colSubgroup d n f, ((Equiv.Perm.sign τ : ℤ) : ℂ) * v (fun k => a (τ k))
  rw [map_sum]
  refine sum_bij (fun τ _ => τ.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ => rfl)
  · exact fun τ _ => (subgroupVal hf _).mpr τ.property
  exact fun τ h => ⟨⟨τ,(subgroupVal hf _).mp h⟩,mem_univ _,rfl⟩
private theorem detVal (hd : 0 < d) (hf : ∀ i : Fin d, lam.rows i = f i.val)
    (U : Matrix (Fin d) (Fin d) ℂ) (a b : Fin n → Fin d) :
    (∏ c : Fin (colCount lam hd),
          Matrix.det (Matrix.of (fun i j : Fin (colLen lam c.val) =>
            U (colEntry lam hd a c i) (colEntry lam hd b c j)))) =
    ∏ c ∈ Finset.range (f 0), (Audit.A2887s2.colMinor U f a b c).det := by
  have hc : colCount lam hd = f 0 := hf ⟨0,hd⟩
  refine prod_bij (fun c _ => c.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_ ?_
  · intro c _
    exact mem_range.mpr (c.isLt.trans_eq hc)
  · intro c h
    exact ⟨⟨c,(mem_range.mp h).trans_eq hc.symm⟩,mem_univ _,rfl⟩
  intro c _
  let e := finCongr (lenVal hf c.val)
  have hv (r : Fin (colLen lam c.val)) :
      (colBoxEquiv lam hd ⟨c,r⟩).val = Audit.A2887s2.boxIndex f (e r).val c.val :=
    boxVal hf (colBoxToBox lam hd ⟨c,r⟩)
  have hl (r : Fin (colLen lam c.val)) : Audit.A2887s2.boxIndex f (e r).val c.val < n := by
    rw [← hv r];exact Fin.isLt _
  rw [← Matrix.det_submatrix_equiv_self e (Audit.A2887s2.colMinor U f a b c.val)]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply,Matrix.submatrix_apply,Audit.A2887s2.colMinor,
    dif_pos (hl i),dif_pos (hl j),colEntry]
  rw [show colBoxEquiv lam hd ⟨c,i⟩ = ⟨_,hl i⟩ from Fin.ext (hv i),
      show colBoxEquiv lam hd ⟨c,j⟩ = ⟨_,hl j⟩ from Fin.ext (hv j)]
private theorem emptyCase (f : ℕ → ℕ) (hf : f 0 = 0)
    (U : Matrix (Fin 0) (Fin 0) ℂ) (a b : Fin 0 → Fin 0) :
    inner ℂ (Audit.A2887s2.basisVec a) (Audit.A2887s2.qAction f
      (Audit.A2887s2.tensorPow U 0 (Audit.A2887s2.basisVec b))) =
    ∏ c ∈ range (f 0), (Audit.A2887s2.colMinor U f a b c).det := by
  have hg : Audit.A2887s2.colSubgroup 0 0 f = {1} := by
    ext τ
    rw [Subsingleton.elim τ 1]
    simp [Audit.A2887s2.colSubgroup]
  rw [← basisVal a,← basisVal b,basisVec,EuclideanSpace.inner_single_left]
  simp [Audit.A2887s2.qAction,Audit.A2887s2.tensorPow,hg,hf,basisVec,
    EuclideanSpace.single,PiLp.single_apply,Subsingleton.elim a b]
  exact Subsingleton.elim _ _

theorem solution : Audit.A2887.claim_2 ↔ Audit.A2887s2.claim_1 := by
  constructor
  · intro h d n f hanti hz hsum U hU a b
    by_cases hd : d = 0
    · subst d
      have hn : n = 0 := by simpa using hsum.symm
      subst n
      exact emptyCase f (hz 0 le_rfl) U a b
    let lam : YoungDiag d n :=
      ⟨fun i => f i.val,fun _ _ h => hanti (Fin.le_def.mp h),
        (Fin.sum_univ_eq_sum_range f d).trans hsum⟩
    have hf : ∀ i : Fin d, lam.rows i = f i.val := fun _ => rfl
    have r := h d n (Nat.pos_of_ne_zero hd) lam U hU a b
    rw [basisVal a,basisVal b,tensorVal,actionVal hf,detVal _ hf] at r
    exact r
  · intro h d n hd lam U hU a b
    let f : ℕ → ℕ := fun i => if hi : i < d then lam.rows ⟨i,hi⟩ else 0
    have hf : ∀ i : Fin d, lam.rows i = f i.val := fun i => by simp [f]
    have hanti : Antitone f := by
      intro i j hij
      by_cases hj : j < d
      · rw [show f j = _ from dif_pos hj, show f i = _ from dif_pos (lt_of_le_of_lt hij hj)]
        exact lam.antitone (Fin.le_def.mpr hij)
      simp [f,hj]
    have hsum : ∑ i ∈ range d, f i = n := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact (Finset.sum_congr rfl (fun i _ => (hf i).symm)).trans lam.sum_eq
    rw [basisVal a,basisVal b,tensorVal,actionVal hf,detVal _ hf]
    exact h d n f hanti (fun i hi => dif_neg (not_lt.mpr hi)) hsum U hU a b

end Sub.S2887s2
