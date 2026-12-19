import Mathlib
import Audit.A7294

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8146

open Audit.A7294

open Matrix Finset Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private def reaches (S : Finset (V × V)) :=
  ∀ u v, Relation.ReflTransGen (fun i j => (i,j) ∈ S ∨ (j,i) ∈ S) u v

private noncomputable def treeSets (E : Finset (V × V)) (m : ℕ) :=
  E.powerset.filter (fun S => S.card = m ∧ reaches S)

private def incidenceZ (E : Finset (V × V)) : Matrix V (V × V) ℤ :=
  Matrix.of fun i p => if p ∈ E then
    (if i = p.1 then 1 else 0) - (if i = p.2 then 1 else 0) else 0

private noncomputable def incidenceR (E : Finset (V × V)) : Matrix V (V × V) ℝ :=
  (incidenceZ E).map (Int.castRingHom ℝ)

private lemma transfer_minors {W : Type} [Fintype W] [DecidableEq W]
    (A : Matrix V W ℝ) (m : ℕ) :
    (∑ R ∈ powersetCard m (univ : Finset V),
      ((A * A.transpose).submatrix (Subtype.val : R → V) Subtype.val).det) =
      ∑ S ∈ powersetCard m (univ : Finset W),
        ((A.transpose * A).submatrix (Subtype.val : S → W) Subtype.val).det := by
  rw [← Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    ← Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hh := Matrix.det_one_add_mul_comm (A.map Polynomial.C)
    ((Polynomial.X : Polynomial ℝ) • A.transpose.map Polynomial.C)
  rw [Matrix.mul_smul, Matrix.smul_mul,← Matrix.map_mul, ← Matrix.map_mul] at hh
  rw [hh]

private lemma rectangular_det {W : Type} [Fintype W] [DecidableEq W]
    (A : Matrix V W ℝ) :
    (A * A.transpose).det =
      ∑ S ∈ powersetCard (Fintype.card V) (univ : Finset W),
        ((A.transpose * A).submatrix (Subtype.val : S → W) Subtype.val).det := by
  rw [← transfer_minors]
  have he : (univ : Finset V).powersetCard (Fintype.card V) = {univ} := by
    rw [←card_univ, powersetCard_self]
  rw [he, sum_singleton]
  let e : ↥(univ : Finset V) ≃ V := ⟨Subtype.val,fun i => ⟨i,mem_univ _⟩,
    fun _ => rfl,fun _ => rfl⟩
  exact (Matrix.det_submatrix_equiv_self e (A*A.transpose)).symm

private def pointOn (R : Finset V) (v : V) (i : R) : ℤ :=
  if i.val = v then 1 else 0

private def submat (E : Finset (V × V)) (R : Finset V) {S : Finset (V × V)}
    (e : R ≃ S) : Matrix R R ℤ :=
  (incidenceZ E).submatrix Subtype.val (fun i => (e i).val)

omit [Fintype V] in
private lemma unit_on_tree {E S : Finset (V × V)} {R : Finset V} (e : R ≃ S)
    (hs : S ⊆ E) (hc : reaches S) {r : V} (hr : r ∉ R) :
    IsUnit (submat E R e).det := by
  let D := submat E R e
  let P := LinearMap.range D.mulVecLin
  have hc' (x y) (hxy : (x,y) ∈ S) : pointOn R x - pointOn R y ∈ P := by
    let j := e.symm ⟨(x,y),hxy⟩
    have hj : (e j).val = (x,y) := congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨Pi.single j 1,?_⟩
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single]
    funext i
    simp [D,submat,incidenceZ,pointOn,hj,hs hxy]
  have hspan (v : V) : pointOn R v ∈ P := by
    have hw := hc r v
    induction hw with
    | refl =>
      have ht : pointOn R r = 0 := by
        funext i
        exact ite_eq_right (fun he => hr (by rw [←he]; exact i.property))
      rw [ht]
      exact P.zero_mem
    | @tail x y _ hxy ih =>
      have hh : pointOn R y - pointOn R x ∈ P := by
        rcases hxy with h|h
        · simpa only [neg_sub] using P.neg_mem (hc' x y h)
        exact hc' y x h
      exact (sub_add_cancel (pointOn R y) (pointOn R x)) ▸ P.add_mem hh ih
  have hvec (j : R) : ∃ z, D.mulVec z = pointOn R j.val := hspan _
  choose z hz using hvec
  let B : Matrix R R ℤ := Matrix.of (fun i j => z j i)
  have hinv : D * B = 1 := by
    ext i j
    change D.mulVec (z j) i = _
    rw [hz,pointOn,Matrix.one_apply]
    simp
  exact IsUnit.of_mul_eq_one B.det (by rw [←Matrix.det_mul,show submat E R e = D from rfl,
    hinv,det_one])

private noncomputable def realSub (E : Finset (V × V)) (R : Finset V)
    {S : Finset (V × V)} (e : R ≃ S) : Matrix R R ℝ :=
  (incidenceR E).submatrix Subtype.val (fun i => (e i).val)

omit [Fintype V] in
private lemma sub_valid {E S : Finset (V × V)} {R : Finset V} (e : R ≃ S)
    (hd : (realSub E R e).det ≠ 0) : S ⊆ E := by
  intro p hp
  by_contra he
  let j := e.symm ⟨p,hp⟩
  have hj : (e j).val = p := congrArg Subtype.val (e.apply_symm_apply _)
  have hz : (realSub E R e).mulVec (Pi.single j (1:ℝ)) = 0 := by
    rw [Matrix.mulVec_single]
    ext i
    simp [realSub,incidenceR,incidenceZ,hj,he]
  have hu := Matrix.mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  have hh := congrFun (hu (hz.trans (Matrix.mulVec_zero _).symm)) j
  simp at hh

private lemma sub_connects {E S : Finset (V × V)} {R : Finset V} (e : R ≃ S)
    (hd : (realSub E R e).det ≠ 0) {r : V} (hr : Rᶜ = {r}) : reaches S := by
  have hs := sub_valid e hd
  intro x y
  let P (v : V) := Relation.ReflTransGen (fun a b => (a,b) ∈ S ∨ (b,a) ∈ S) x v
  let f (v : V) : ℝ := (if P v then 1 else 0) - (if P r then 1 else 0)
  have hf (a b) (he : (a,b) ∈ S) : f a = f b := by
    have hh : P a ↔ P b := ⟨fun h => h.tail (.inl he),fun h => h.tail (.inr he)⟩
    simp [f,hh]
  have hzero : f r = 0 := sub_self _
  have hout (i : V) (hi : i ∉ R) : i = r := by
    have hh := mem_compl.mpr hi
    rw [hr,mem_singleton] at hh
    exact hh
  let D := realSub E R e
  have hh : D.transpose *ᵥ (fun i : R => f i.val) = 0 := by
    funext j
    let a := (e j).val.1
    let b := (e j).val.2
    have he : (a,b) ∈ S := (e j).property
    have hcol (i : R) :
        D i j * f i.val = (if i.val=a then f i.val else 0) - (if i.val=b then f i.val else 0) := by
      change (↑(if (a,b) ∈ E then ((if i.val=a then (1:ℤ) else 0) -
        (if i.val=b then 1 else 0)) else 0):ℝ) * f i.val = _
      rw [ite_eq_left (hs he)]
      split_ifs <;> norm_num
    have hsum (v : V) : (∑ i : R, if i.val=v then f i.val else 0) = f v := by
      have he' := Finset.sum_subtype R (p := fun x => x ∈ R) (F := inferInstanceAs (Fintype R)) (fun _ => Iff.rfl)
        (fun i => if i=v then f i else 0)
      rw [←he',sum_ite_eq']
      split
      · rfl
      · rename_i hn
        rw [hout v hn,hzero]
    change (∑ i : R, D i j * f i.val) = 0
    simp only [hcol,sum_sub_distrib,hsum,hf a b he,sub_self]
  have ht : IsUnit D.transpose := by
    rw [isUnit_iff_isUnit_det,det_transpose,isUnit_iff_ne_zero]
    exact hd
  have hz := Matrix.mulVec_injective_of_isUnit ht (hh.trans (Matrix.mulVec_zero _).symm)
  have hall (i : V) : f i = 0 := by
    by_cases hi : i ∈ R
    · exact congrFun hz ⟨i,hi⟩
    rw [hout i hi,hzero]
  have h1 := hall x
  have h2 := hall y
  have hx : P x := .refl
  change P y
  by_contra hy
  simp only [f,ite_eq_left hx,ite_eq_right hy] at h1 h2
  linarith

private lemma minor_term {E S : Finset (V × V)} {R : Finset V} (e : R ≃ S)
    {r : V} (hr : Rᶜ = {r}) :
    let M := (incidenceR E).submatrix (Subtype.val : R → V) id
    ((M.transpose * M).submatrix (Subtype.val : S → V × V) Subtype.val).det =
      if S ⊆ E ∧ reaches S then 1 else 0 := by
  intro M
  rw [←Matrix.det_submatrix_equiv_self e]
  change ((realSub E R e).transpose * realSub E R e).det = _
  rw [Matrix.det_mul,det_transpose]
  split
  · rename_i hv
    have hn : r ∉ R := mem_compl.mp (hr.symm ▸ mem_singleton_self _)
    have hx : (realSub E R e).det = Int.castRingHom ℝ (submat E R e).det :=
      ((Int.castRingHom ℝ).map_det _).symm
    rcases Int.isUnit_iff.mp (unit_on_tree e hv.1 hv.2 hn) with h|h <;> simp [hx,h]
  · rename_i hv
    have hz : (realSub E R e).det = 0 :=
      of_not_not fun hd => hv ⟨sub_valid e hd,sub_connects e hd hr⟩
    rw [hz,mul_zero]

private lemma omitted_count (E : Finset (V × V)) {m : ℕ} (hm : Fintype.card V = m+1)
    {R : Finset V} (hR : R.card = m) :
    (((incidenceR E) * (incidenceR E).transpose).submatrix
      (Subtype.val : R → V) Subtype.val).det = ((treeSets E m).card:ℝ) := by
  obtain ⟨r,hr⟩ := card_eq_one.mp (show Rᶜ.card = 1 by rw [card_compl,hm,hR]; omega)
  let D := (incidenceR E).submatrix (Subtype.val : R → V) id
  change (D * D.transpose).det = _
  rw [rectangular_det, Fintype.card_coe,hR]
  have ht : treeSets E m =
      (powersetCard m (univ : Finset (V × V))).filter (fun S => S ⊆ E ∧ reaches S) := by
    ext S
    simp [treeSets,mem_powersetCard,and_left_comm]
  rw [ht]
  calc
    _ = ∑ S ∈ powersetCard m (univ : Finset (V × V)),
        if S ⊆ E ∧ reaches S then (1:ℝ) else 0 := by
      refine sum_congr rfl fun S hS => ?_
      let e : R ≃ S := Fintype.equivOfCardEq
        (by rw [Fintype.card_coe,Fintype.card_coe,hR,(mem_powersetCard.mp hS).2])
      exact minor_term (E := E) e hr
    _ = _ := by rw [←sum_filter]; simp

private lemma matrix_tree (E : Finset (V × V)) (m : ℕ) (hm : Fintype.card V = m+1) :
    ((incidenceR E) * (incidenceR E).transpose).charpoly.coeff 1 =
      (-1:ℝ)^m * ((m:ℝ)+1) * (treeSets E m).card := by
  have hh := ((incidenceR E) * (incidenceR E).transpose).charpoly_coeff_eq_sum_minors m (by omega)
  rw [hm,Nat.add_sub_cancel_left] at hh
  rw [hh, mul_assoc]
  congr 1
  calc
    _ = ∑ _R ∈ powersetCard m (univ : Finset V), ((treeSets E m).card:ℝ) :=
      sum_congr rfl fun R hR => omitted_count E hm (mem_powersetCard.mp hR).2
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,hm,
        Nat.choose_symm_of_eq_add (show m+1=m+1 by rfl)]
      simp

omit [Fintype V] in
private lemma incident_row (E : Finset (V × V)) (x a b : V) :
    incidenceR E x (a,b) = if (a,b) ∈ E then (if x=a then 1 else 0) -
      (if x=b then 1 else 0) else 0 := by
  simp only [incidenceR,incidenceZ,Matrix.map_apply,of_apply]
  split_ifs <;> norm_num

private lemma gram_row (E : Finset (V × V)) (x y : V) :
    (incidenceR E * (incidenceR E).transpose) x y =
      (if x=y then (∑ b, if (x,b) ∈ E then (1:ℝ) else 0) +
        (∑ a, if (a,x) ∈ E then (1:ℝ) else 0) else 0) -
      (if (x,y) ∈ E then 1 else 0) - (if (y,x) ∈ E then 1 else 0) := by
  have ht (a b : V) :
      incidenceR E x (a,b) * incidenceR E y (a,b) =
      ((if x=a then (if y=a then (if (a,b) ∈ E then (1:ℝ) else 0) else 0) else 0) +
       (if x=b then (if y=b then (if (a,b) ∈ E then (1:ℝ) else 0) else 0) else 0)) -
       (if x=a then (if y=b then (if (a,b) ∈ E then (1:ℝ) else 0) else 0) else 0) -
       (if y=a then (if x=b then (if (a,b) ∈ E then (1:ℝ) else 0) else 0) else 0) := by
    rw [incident_row,incident_row]
    by_cases he : (a,b) ∈ E
    · simp only [ite_eq_left he]
      split_ifs <;> norm_num
    simp [he]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply,ht,sum_sub_distrib,sum_add_distrib,sum_ite_irrel,
    sum_const_zero,sum_ite_eq,mem_univ,ite_true]
  rcases eq_or_ne x y with rfl|hne
  · simp
  simp [hne,hne.symm]

private lemma lap_from_edges (E : Finset (V × V)) (adj : V → V → Prop)
    [DecidableRel adj] (h : ∀ x y, ((x,y) ∈ E ∨ (y,x) ∈ E) ↔ adj x y)
    (h1 : ∀ x y, (x,y) ∈ E → (y,x) ∉ E) (x y : V) :
    (incidenceR E * (incidenceR E).transpose) x y =
      (if x=y then (∑ b, if adj x b then (1:ℝ) else 0) else 0) -
      (if adj x y then 1 else 0) := by
  have hh (a b : V) :
      (if (a,b) ∈ E then (1:ℝ) else 0) + (if (b,a) ∈ E then 1 else 0) =
        if adj a b then 1 else 0 := by
    by_cases he : (a,b) ∈ E
    · simp [he,h1 a b he,(h a b).mp (.inl he)]
    simp [← h a b,he]
  rw [gram_row,← sum_add_distrib,sub_sub,hh]
  simp_rw [hh]

private lemma lap_is_gram (n : ℕ) :
    incidenceR (octagonEdgeFinset n) * (incidenceR (octagonEdgeFinset n)).transpose =
      laplacianMatrix n := by
  let adj (x y : Fin (6*n+2)) := octagonAdj x.val y.val = true
  have he (x y : Fin (6*n+2)) :
      ((x,y) ∈ octagonEdgeFinset n ∨ (y,x) ∈ octagonEdgeFinset n) ↔ adj x y := by
    have hs : octagonAdj y.val x.val = octagonAdj x.val y.val := by
      unfold octagonAdj
      apply Bool.eq_iff_iff.mpr
      simp
      grind
    simp only [octagonEdgeFinset,mem_filter,mem_univ,true_and,adj,hs]
    rcases lt_trichotomy x y with h|rfl|h
    · simp [h]
    · simp [octagonAdj]
    simp [h]
  have hh (x y : Fin (6*n+2)) : (x,y) ∈ octagonEdgeFinset n → (y,x) ∉ octagonEdgeFinset n :=
    fun hx hy => (mem_filter.mp hx).2.1.not_gt (mem_filter.mp hy).2.1
  ext x y
  have hd : (∑ j, if adj x j then (1:ℝ) else 0) = octagonDegree n x.val := by
    unfold adj octagonDegree octagonVertices
    rw [Fin.sum_univ_eq_sum_range (fun j => if octagonAdj x.val j then (1:ℝ) else 0)]
    rw [←List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,
      List.toFinset_range,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [lap_from_edges _ adj he hh,hd,laplacianMatrix]
  rcases eq_or_ne x y with rfl|hne
  · simp [adj,octagonAdj]
  simp only [ite_eq_right hne,adj]
  split <;> simp

private def lineEdges (m : ℕ) :=
  (univ : Finset (Fin m)).image (fun i => (i.castSucc,i.succ))

private lemma edge_pair {m : ℕ} (i j : Fin (m+1)) :
    (i,j) ∈ lineEdges m ↔ i.val+1=j.val := by
  constructor
  · intro h
    obtain ⟨k,_,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    rfl
  intro h
  let k : Fin m := ⟨i.val,by omega⟩
  exact mem_image.mpr ⟨k,mem_univ _, Prod.ext (Fin.ext rfl) (Fin.ext h)⟩

private lemma line_count (m : ℕ) : (treeSets (lineEdges m) m).card = 1 := by
  have hr (i : Fin (m+1)) :
      Relation.ReflTransGen (fun x y => (x,y) ∈ lineEdges m ∨ (y,x) ∈ lineEdges m) 0 i := by
    induction i using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail (.inl ((edge_pair _ _).mpr rfl))
  have hc : reaches (lineEdges m) := by
    intro x y
    have hl := hr x
    have hl' : Relation.ReflTransGen
        (fun a b => (a,b) ∈ lineEdges m ∨ (b,a) ∈ lineEdges m) x 0 := by
      clear y
      induction hl with
      | refl => exact .refl
      | tail _ he ih => exact .head he.symm ih
    exact hl'.trans (hr y)
  have he : (lineEdges m).card = m := by
    have hi : Function.Injective (fun i : Fin m => (i.castSucc,i.succ)) :=
      fun _ _ h => Fin.succ_injective _ (Prod.mk.inj h).2
    rw [lineEdges,card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  refine card_eq_one.mpr ⟨lineEdges m,?_⟩
  ext S
  simp only [treeSets,mem_filter,mem_powerset,mem_singleton]
  exact ⟨fun h => eq_of_subset_of_card_le h.1 (by rw [h.2.1,he]),by
    rintro rfl; exact ⟨Subset.rfl,he,hc⟩⟩

private noncomputable def lineGram (m : ℕ) :=
  incidenceR (lineEdges m) * (incidenceR (lineEdges m)).transpose

private lemma line_row {m : ℕ} (i j : Fin (m+1)) :
    lineGram m i j =
      (if i=j then (if i.val=0 then 0 else 1) + (if i.val=m then 0 else 1) else 0) -
      (if i.val+1=j.val ∨ j.val+1=i.val then 1 else 0) := by
  let adj (x y : Fin (m+1)) := x.val+1=y.val ∨ y.val+1=x.val
  have he (x y : Fin (m+1)) :
      ((x,y) ∈ lineEdges m ∨ (y,x) ∈ lineEdges m) ↔ adj x y := by simp only [edge_pair,adj]
  have hh (x y : Fin (m+1)) : (x,y) ∈ lineEdges m → (y,x) ∉ lineEdges m :=
    by simp only [edge_pair]; omega
  have hs (k : Fin (m+1)) :
      (if adj i k then (1:ℝ) else 0) =
        (if i.val=0 then 0 else if i.val-1=k.val then 1 else 0) +
        (if i.val+1=k.val then 1 else 0) := by
    unfold adj
    split_ifs <;> first | norm_num; done | omega
  rw [lineGram, lap_from_edges _ adj he hh]
  simp only [hs,sum_add_distrib,sum_ite_irrel,sum_const_zero]
  rw [Fin.sum_univ_eq_sum_range (fun k => if i.val-1=k then (1:ℝ) else 0),
    Fin.sum_univ_eq_sum_range (fun k => if i.val+1=k then (1:ℝ) else 0)]
  rw [← hs j]
  simp only [sum_ite_eq,mem_range,ite_eq_left (by omega : i.val-1 < m+1),adj]
  by_cases h : i.val=m
  · simp only [h,lt_self_iff_false,ite_false,ite_true]
  simp only [ite_eq_left (by omega : i.val+1 < m+1),ite_eq_right h]

private lemma line_coeff (m : ℕ) :
    (((2:ℝ) • lineGram m).charpoly.coeff 1) =
      (-1:ℝ)^m * ((m:ℝ)+1) * 2^m := by
  have hh := ((2:ℝ) • lineGram m).charpoly_coeff_eq_sum_minors m (by simp)
  rw [Fintype.card_fin,Nat.add_sub_cancel_left] at hh
  rw [hh,mul_assoc]
  congr 1
  calc
    _ = ∑ _R ∈ powersetCard m (univ : Finset (Fin (m+1))), (2:ℝ)^m := by
      refine sum_congr rfl fun R hR => ?_
      have hr := (mem_powersetCard.mp hR).2
      change ((2:ℝ) • (lineGram m).submatrix (Subtype.val : R → Fin (m+1)) Subtype.val).det = _
      rw [Matrix.det_smul,Fintype.card_coe,hr,lineGram,
        omitted_count (lineEdges m) (Fintype.card_fin _) hr,line_count,Nat.cast_one,mul_one]
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,
        Nat.choose_symm_of_eq_add (show m+1=m+1 by rfl)]
      simp

private lemma line_zero (m : ℕ) :
    (((2:ℝ) • lineGram m).charpoly.coeff 0) = 0 := by
  let e := fun _ : Fin (m+1) => (1:ℝ)
  have hz : (incidenceR (lineEdges m)).transpose *ᵥ e = 0 := by
    funext p
    rcases p with ⟨a,b⟩
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,incident_row,e,mul_one]
    by_cases h : (a,b) ∈ lineEdges m <;> simp [h,sum_sub_distrib]
  have hd : ((2:ℝ) • lineGram m).det = 0 := by
    by_contra hn
    have hi := Matrix.mulVec_injective_of_isUnit
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
    have h0 : e = 0 := hi (by
      rw [Matrix.mulVec_zero,Matrix.smul_mulVec,lineGram, ←Matrix.mulVec_mulVec,hz,
        Matrix.mulVec_zero,smul_zero])
    have hh := congrFun h0 0
    simp [e] at hh
  rw [Matrix.det_eq_sign_charpoly_coeff] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by simp)

private lemma pairColumns {R : Type} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ range (2*m), f i) = ∑ j ∈ range m, (f (2*j) + f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih,add_assoc]

private def degAt (n k : ℕ) :=
  (if k=0 then 0 else 2) + (if k=3*n then 0 else 2) + (if k%3=0 then 1 else 0)

private lemma degree_eval (n x : ℕ) (hx : x < 6*n+2) :
    octagonDegree n x = degAt n (x/2) := by
  let f (y : ℕ) := if octagonAdj x y then 1 else 0
  let a := x/2
  have he (i : ℕ) : f (2*i) + f (2*i+1) =
      (if a+1=i then 2 else 0) +
      (if a=0 then 0 else if a-1=i then 2 else 0) +
      (if a%3=0 then if a=i then 1 else 0 else 0) := by
    have h0 : x=2*a ∨ x=2*a+1 := by dsimp [a]; omega
    simp only [f,octagonAdj, Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
      show 2*i/2=i by omega, show (2*i+1)/2=i by omega, or_assoc, and_assoc]
    change (if a+1=i ∨ i+1=a ∨ x ≠ 2*i ∧ a=i ∧ a%3=0 then 1 else 0) +
      (if a+1=i ∨ i+1=a ∨ x ≠ 2*i+1 ∧ a=i ∧ a%3=0 then 1 else 0) = _
    by_cases h : a=i
    · subst i
      have hlt : (if a=0 then 0 else if a-1=a then 2 else 0) = 0 := by split_ifs <;> omega
      rw [hlt]
      by_cases h3 : a%3=0
      · rcases h0 with h1|h1 <;> simp only [h1,h3] <;> simp
      simp [h3]
    by_cases ha : a=0
    · have hni : 0 ≠ i := by omega
      simp [ha,hni, Ne.symm hni]
      split <;> rfl
    have hh : i+1=a ↔ a-1=i := by omega
    simp [h,ha,hh]
    split_ifs <;> omega
  have ht : octagonDegree n x = ∑ i ∈ range (2*(3*n+1)), f i := by
    unfold octagonDegree octagonVertices
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),List.toFinset_filter,
      List.toFinset_range, card_filter,show 6*n+2 = 2*(3*n+1) by omega]
  rw [ht, pairColumns]
  simp only [he,sum_add_distrib,sum_ite_irrel,sum_ite_eq,mem_range,sum_const_zero]
  dsimp [a,degAt]
  split_ifs <;> omega
variable {n : ℕ}

private abbrev Node (n : ℕ) := Fin (6*n+2)
private abbrev Cell (n : ℕ) := Fin (3*n+1)

private def level (i : Node n) : Cell n := ⟨i.val / 2,by omega⟩

private lemma level_left (c : Cell n) : level (octagonVertex n c) = c := by
  ext
  simp [level,octagonVertex]

private lemma level_right (c : Cell n) : level (octagonVertexOdd n c) = c := by
  ext
  dsimp [level,octagonVertexOdd]
  omega

private def chord (k : ℕ) : ℝ := if k%3=0 then 1 else 0

private noncomputable def splitRate (n k : ℕ) : ℝ := (degAt n k:ℝ) + chord k

private lemma possible_nodes (u : Node n) (c : Cell n) (h : level u = c) :
    u = octagonVertex n c ∨ u = octagonVertexOdd n c := by
  have hh : u.val/2 = c.val := congrArg Fin.val h
  rw [Fin.ext_iff,Fin.ext_iff]
  dsimp [octagonVertex,octagonVertexOdd]
  omega

private lemma distinct_nodes (c : Cell n) : octagonVertex n c ≠ octagonVertexOdd n c := by
  intro h
  have hh := congrArg Fin.val h
  dsimp [octagonVertex,octagonVertexOdd] at hh
  omega


private lemma anti_lap (n : ℕ) :
    laplacianBlockS n = diagonal (fun i : Cell n => splitRate n i.val) := by
  ext i j
  have hdiv : ∀ k, 2*k/2=k := by intro k; omega
  have hdiv' : ∀ k, (2*k+1)/2=k := by intro k; omega
  have he : octagonVertex n i = octagonVertex n j ↔ i.val = j.val := by
    unfold octagonVertex
    rw [Fin.ext_iff]
    dsimp
    omega
  have hne : octagonVertex n i ≠ octagonVertexOdd n j := by
    intro h
    have ha := congrArg Fin.val h
    dsimp [octagonVertex,octagonVertexOdd] at ha
    omega
  rw [laplacianBlockS,blockS,laplacianMatrix,laplacianMatrix,
    Matrix.diagonal_apply,ite_eq_right hne,degree_eval _ _ (octagonVertex n i).isLt]
  rcases eq_or_ne i j with rfl|hij
  · simp [splitRate,chord,octagonVertex,octagonVertexOdd,octagonAdj,hdiv,hdiv']
    split <;> ring
  have hne' := mt he.mp (show i.val ≠ j.val from fun h => hij (Fin.ext h))
  simp only [ite_eq_right hij,ite_eq_right hne']
  have h0 : i.val ≠ j.val := fun h => hij (Fin.ext h)
  simp [octagonVertex,octagonVertexOdd,octagonAdj,hdiv,hdiv',h0]


private lemma degree_kind (n : ℕ) (hn : 1 ≤ n) (i : Cell n) :
    splitRate n i.val = if degAt n i.val = 5 then 6 else 4 := by
  unfold splitRate chord degAt
  split_ifs <;> first | norm_num; done | omega

private lemma lap_line (n : ℕ) : laplacianBlockA n = (2:ℝ) • lineGram (3*n) := by
  ext i j
  have hdiv : ∀ k, 2*k/2=k := by intro k; omega
  have hdiv' : ∀ k, (2*k+1)/2=k := by intro k; omega
  have hne : octagonVertex n i ≠ octagonVertexOdd n j := by
    intro h
    have he := congrArg Fin.val h
    dsimp [octagonVertex,octagonVertexOdd] at he
    omega
  have he : octagonVertex n i = octagonVertex n j ↔ i.val = j.val := by
    unfold octagonVertex
    rw [Fin.ext_iff]
    dsimp
    omega
  simp only [laplacianBlockA, blockA, laplacianMatrix, hne, he, ite_false,
    degree_eval n _ (octagonVertex n i).isLt,Matrix.smul_apply, smul_eq_mul,line_row]
  rcases eq_or_ne i j with rfl|hij
  · simp [octagonVertex,octagonVertexOdd,octagonAdj,hdiv,hdiv',degAt]
    split_ifs <;> norm_num
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  simp [hij,hij',octagonVertex,octagonVertexOdd,octagonAdj,hdiv,hdiv']
  split <;> norm_num

private lemma split_poly {K : Type} [Fintype K] [DecidableEq K] (A B : Matrix K K ℝ) :
    (fromBlocks A B B A).charpoly = (A+B).charpoly * (A-B).charpoly := by
  let I : Matrix K K ℝ := 1
  let P := fromBlocks I I I (-I)
  have hp : P * P = (2:ℝ) • (1:Matrix (K ⊕ K) (K ⊕ K) ℝ) := by
    unfold P I
    rw [fromBlocks_multiply,two_smul]
    ext (i|i) (j|j) <;> simp [Matrix.one_apply]
  have hu : IsUnit P := by
    refine IsUnit.of_mul_eq_one ((1/2:ℝ) • P) ?_
    rw [Matrix.mul_smul,hp,smul_smul]
    norm_num
  have ht : fromBlocks A B B A * P = P * fromBlocks (A+B) 0 0 (A-B) := by
    unfold P I
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp [sub_eq_add_neg,add_comm]
  rw [Matrix.charpoly_eq_of_mul_eq_mul
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det P).mp hu)) ht,
    charpoly_fromBlocks_zero₁₂]

private lemma lap_char (n : ℕ) :
    (laplacianMatrix n).charpoly = (laplacianBlockA n).charpoly * (laplacianBlockS n).charpoly := by
  let f : Cell n ⊕ Cell n → Node n := Sum.elim (octagonVertex n) (octagonVertexOdd n)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card f).mpr
    refine ⟨?_,by simp [Cell,Node,Fintype.card_sum]; omega⟩
    intro u
    rcases possible_nodes u (level u) rfl with h|h
    · exact ⟨Sum.inl (level u),h.symm⟩
    exact ⟨Sum.inr (level u),h.symm⟩
  let e := Equiv.ofBijective f hf
  let A := (laplacianMatrix n).submatrix (octagonVertex n) (octagonVertex n)
  let B := (laplacianMatrix n).submatrix (octagonVertex n) (octagonVertexOdd n)
  have hcross (i j : Cell n) :
      laplacianMatrix n (octagonVertexOdd n i) (octagonVertex n j) = B i j := by
    have h1 : 2*i.val+1 ≠ 2*j.val := by omega
    have h2 : 2*i.val ≠ 2*j.val+1 := by omega
    simp [B,laplacianMatrix,octagonVertex,octagonVertexOdd,Fin.ext_iff,h1,h2,octagonAdj,
      show (2*i.val+1)/2=i.val by omega,show (2*j.val+1)/2=j.val by omega]
  have hsame (i j : Cell n) :
      laplacianMatrix n (octagonVertexOdd n i) (octagonVertexOdd n j) = A i j := by
    have he : octagonDegree n (2*i.val+1) = octagonDegree n (2*i.val) := by
      rw [degree_eval _ _ (by omega),degree_eval _ _ (by omega),
        show (2*i.val+1)/2=i.val by omega, show 2*i.val/2=i.val by omega]
    simp [A,laplacianMatrix,octagonVertex,octagonVertexOdd,Fin.ext_iff,he,octagonAdj,
      show (2*i.val+1)/2=i.val by omega,show (2*j.val+1)/2=j.val by omega]
  have he : Matrix.reindex e.symm e.symm (laplacianMatrix n) = fromBlocks A B B A := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact hcross i j
    exact hsame i j
  rw [← Matrix.charpoly_reindex e.symm, he,split_poly]
  rfl

private lemma triple_prod (f : ℕ → ℝ) (n : ℕ) :
    (∏ i ∈ range (3*n), f i) = ∏ j ∈ range n, (f (3*j)*f (3*j+1)*f (3*j+2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,prod_range_succ,prod_range_succ,prod_range_succ,prod_range_succ,ih]
    simp [mul_assoc]

private lemma anti_det (n : ℕ) (hn : 1 ≤ n) :
    (laplacianBlockS n).det = (4:ℝ)^(2*n+2) * 6^(n-1) := by
  have he (j : ℕ) (hj : j < n) :
      splitRate n (3*j) * splitRate n (3*j+1) * splitRate n (3*j+2) =
        (if j = 0 then (4:ℝ) else 6) * 4 * 4 := by
    have h1 := degree_kind n hn (⟨3*j, by omega⟩ : Cell n)
    have h2 := degree_kind n hn (⟨3*j+1, by omega⟩ : Cell n)
    have h3 := degree_kind n hn (⟨3*j+2, by omega⟩ : Cell n)
    dsimp only at h1 h2 h3
    have hd1 : degAt n (3*j+1) = 4 := by
      rw [degAt,ite_eq_right (by omega : ¬ 3*j+1=0),ite_eq_right (by omega : ¬ 3*j+1=3*n),
        Nat.mul_add_mod]
      rfl
    have hd2 : degAt n (3*j+2) = 4 := by
      rw [degAt,ite_eq_right (by omega : ¬ 3*j+2=0),ite_eq_right (by omega : ¬ 3*j+2=3*n),
        Nat.mul_add_mod]
      rfl
    rw [h1,h2,h3,hd1,hd2]
    by_cases hz : j = 0
    · rw [show degAt n (3*j) = 3 by unfold degAt; split_ifs <;> omega,ite_eq_left hz]
      norm_num
    rw [show degAt n (3*j) = 5 by unfold degAt; split_ifs <;> omega,ite_eq_right hz]
    norm_num
  have hend : splitRate n (3*n) = 4 := by
    have h := degree_kind n hn (⟨3*n,by omega⟩ : Cell n)
    dsimp only at h
    rw [h,show degAt n (3*n) = 3 by simp [degAt, show n ≠ 0 by omega]]
    norm_num
  have hs : (∏ j ∈ range n, if j=0 then (4:ℝ) else 6) = 4 * 6^(n-1) := by
    rw [← mul_prod_erase _ _ (mem_range.mpr hn),ite_eq_left rfl]
    congr 1
    calc
      _ = ∏ _j ∈ (range n).erase 0, (6:ℝ) :=
        prod_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
      _ = _ := by rw [prod_const,card_erase_of_mem (mem_range.mpr hn),card_range]
  rw [anti_lap,det_diagonal,Fin.prod_univ_eq_prod_range (splitRate n),prod_range_succ,
    hend,triple_prod,prod_congr rfl (fun j hj => he j (mem_range.mp hj)),prod_mul_distrib,
    prod_mul_distrib, hs, prod_const, card_range,pow_add,mul_comm 2 n,pow_mul]
  ring

private lemma coeff_product (a b : Polynomial ℝ) (h : a.coeff 0 = 0) :
    (a*b).coeff 1 = a.coeff 1 * b.coeff 0 := by
  rw [Polynomial.coeff_mul, show HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} by decide]
  simp [h]

theorem prove_claim_4 : Audit.A7294.claim_4 := by
  intro n hn
  have he := matrix_tree (octagonEdgeFinset n) (6*n+1) (Fintype.card_fin _)
  have hc : (treeSets (octagonEdgeFinset n) (6*n+1)).card = spanningTreeCount n := by
    unfold treeSets spanningTreeCount
    apply congrArg Finset.card
    ext s
    rw [Finset.mem_filter,Finset.mem_filter]
    rfl
  have hb : (laplacianBlockS n).charpoly.coeff 0 =
      (-1:ℝ)^(3*n+1) * (4^(2*n+2) * 6^(n-1)) := by
    have hh := Matrix.det_eq_sign_charpoly_coeff (laplacianBlockS n)
    rw [Fintype.card_fin,anti_det n hn] at hh
    rw [hh,←mul_assoc,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
  rw [hc,lap_is_gram,lap_char,lap_line,coeff_product _ _ (line_zero _),line_coeff,hb] at he
  have hnz : (-1:ℝ)^(6*n+1) ≠ 0 := by simp
  have hs : (-1:ℝ)^(6*n+1) = (-1:ℝ)^(3*n)*(-1:ℝ)^(3*n+1) := by
    rw [←pow_add,show 3*n+(3*n+1)=6*n+1 by omega]
  have ht : (2:ℝ)^(3*n) * (4^(2*n+2) * 6^(n-1)) =
      2 * (2^(8*n+2) * 3^(n-1)) := by
    rw [show (4:ℝ)=2^2 by norm_num, ← pow_mul, show (6:ℝ)=2*3 by norm_num,
      mul_pow,←mul_assoc,←mul_assoc,←pow_add,←pow_add,←mul_assoc,
      ← pow_succ',show 3*n+2*(2*n+2)+(n-1) = 8*n+2+1 by omega]
  have hp : 0 < ((↑(6*n+1:ℕ):ℝ)+1) := by positivity
  suffices hz : (spanningTreeCount n:ℝ) = 2^(8*n+2) * 3^(n-1) by exact_mod_cast hz
  apply mul_left_cancel₀ (mul_ne_zero hnz hp.ne')
  rw [←he,hs]
  push_cast
  linear_combination ((-1:ℝ)^(3*n) * (-1:ℝ)^(3*n+1) * (3*n+1)) * ht

end Sub.S8146
