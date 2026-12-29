import Mathlib
import Audit.A1640
import Audit.A1640s11

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1640s11

open Audit.A1640 Finset
open Audit.A1640s11 (listSum listGetBool indicatorFromSeq setFromSeq strictlyInc listLe schubertLe schubertBases uniformBases panhandleBases)

private def sameLengthBelow (n : ℕ) (T S : Finset (Fin n)) : Prop :=
  if h : T.card = S.card then
    ∀ i : Fin T.card, T.orderEmbOfFin rfl i ≤ S.orderEmbOfFin h.symm i
  else False

variable {N : ℕ}

private theorem countTail {k : ℕ} (T : Finset (Fin N)) (h : T.card = k) (x : Fin N) :
    (T.filter (fun y => x ≤ y)).card =
        (univ.filter (fun i => x ≤ T.orderEmbOfFin h i)).card := by
  symm
  apply card_bij (fun i _ => T.orderEmbOfFin h i)
  · exact fun i hi => mem_filter.mpr ⟨orderEmbOfFin_mem _ _ _,(mem_filter.mp hi).2⟩
  · exact fun i _ j _ e => (T.orderEmbOfFin h).injective e
  · intro y hy
    obtain ⟨a,b⟩ := mem_filter.mp hy
    have r : y ∈ Set.range (T.orderEmbOfFin h) := by simpa
    obtain ⟨i,rfl⟩ := r
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩

private theorem tails (T S : Finset (Fin N)) (e : T.card = S.card) :
    (schubertMatroid N S).indep T ↔ sameLengthBelow N T S := by
  rw [sameLengthBelow,dif_pos e]
  let t := T.orderEmbOfFin rfl
  let s := S.orderEmbOfFin e.symm
  change (∀ x : Fin N, (T.filter (fun y => x ≤ y)).card ≤ (S.filter (fun y => x ≤ y)).card) ↔
    ∀ i, t i ≤ s i
  constructor
  · intro h i
    by_contra! bad
    have sub : (univ.filter (fun j => t i ≤ s j)) ⊆ univ.filter (fun j => t i ≤ t j) := by
      intro j hj
      have u : s i < s j := bad.trans_le (mem_filter.mp hj).2
      exact mem_filter.mpr ⟨mem_univ _,t.monotone ((s.lt_iff_lt.mp u).le)⟩
    have strict := card_lt_card ((ssubset_iff_of_subset sub).mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,le_rfl⟩,fun m => bad.not_ge (mem_filter.mp m).2⟩)
    have v := h (t i)
    rw [countTail T rfl,countTail S e.symm] at v
    exact strict.not_ge v
  · intro h x
    rw [countTail T rfl,countTail S e.symm]
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hi).2 (h i)⟩

private theorem fullSize (S I : Finset (Fin N)) (h : (schubertMatroid N S).indep I) :
    I.card ≤ S.card := by
  cases N with
  | zero => simp [show I = ∅ from eq_empty_of_forall_notMem (fun i => i.elim0)]
  | succ n =>
    have b := h ⟨0,Nat.succ_pos n⟩
    simpa using b

private theorem basis (S T : Finset (Fin N)) :
    isBasis (schubertMatroid N S) T ↔ sameLengthBelow N T S := by
  constructor
  · rintro ⟨h,p⟩
    have e : T.card = S.card := by
      refine le_antisymm (fullSize S T h) (le_of_not_gt ?_)
      intro bad
      have self : (schubertMatroid N S).indep S := fun _ => le_rfl
      obtain ⟨j,hj,q⟩ := (schubertMatroid N S).exchange h self bad
      have ins := p _ q (subset_insert j T)
      exact (mem_sdiff.mp hj).2 (ins ▸ mem_insert_self j T)
    exact (tails T S e).mp h
  · intro h
    by_cases e : T.card = S.card
    · refine ⟨(tails T S e).mpr h,?_⟩
      intro I hi sub
      exact (eq_of_subset_of_card_le sub ((fullSize S I hi).trans e.symm.le)).symm
    · simp [sameLengthBelow,e] at h

private theorem inc_iff (L : List ℕ) : strictlyInc L ↔ L.SortedLT := by
  rw [List.sortedLT_iff_pairwise]
  induction L with
  | nil => simp [strictlyInc]
  | cons a l ih =>
    cases l with
    | nil => simp [strictlyInc]
    | cons b t =>
      rw [strictlyInc,ih]
      conv_rhs => rw [List.pairwise_cons]
      constructor
      · rintro ⟨u,v⟩
        refine ⟨?_,v⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl|mem
        · exact u
        · exact u.trans ((List.pairwise_cons.mp v).1 x mem)
      · rintro ⟨u,v⟩
        exact ⟨u b (List.mem_cons_self ..),v⟩

private theorem lists (L R : List ℕ) :
    listLe L R ↔ L.length = R.length ∧
      ∀ (i : ℕ) (h : i < L.length) (g : i < R.length), L[i] ≤ R[i] := by
  induction L generalizing R with
  | nil => cases R <;> simp [listLe]
  | cons a l ih =>
    cases R with
    | nil => simp [listLe]
    | cons b r =>
      rw [listLe,ih]
      constructor
      · rintro ⟨e,u,v⟩
        refine ⟨by simp [u],?_⟩
        rintro (_|i) h g
        · exact e
        · exact v i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ g)
      · rintro ⟨u,v⟩
        exact ⟨v 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), by simpa using u,
          fun i h g => v (i+1) (Nat.succ_lt_succ h) (Nat.succ_lt_succ g)⟩

private def label (i : Fin N) : ℕ := i.val + 1
private def labels (S : Finset (Fin N)) : Finset ℕ := S.image label
private def ordered (S : Finset (Fin N)) :=
  List.ofFn (fun i : Fin S.card => label (S.orderEmbOfFin rfl i))

private theorem sortOK (S : Finset (Fin N)) : (ordered S).SortedLT := by
  rw [List.sortedLT_iff_pairwise,List.pairwise_iff_getElem,ordered]
  intro i j h k e
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact Nat.add_lt_add_right ((S.orderEmbOfFin rfl).strictMono (show
    (⟨i,by simpa using h⟩ : Fin S.card) < ⟨j,by simpa using k⟩ from e)) 1

private theorem inSort (S : Finset (Fin N)) (x : ℕ) : x ∈ ordered S ↔ x ∈ labels S := by
  rw [ordered,List.mem_ofFn,labels,mem_image]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,orderEmbOfFin_mem _ _ _,rfl⟩
  · rintro ⟨i,h,rfl⟩
    have v : i ∈ Set.range (S.orderEmbOfFin rfl) := by simpa
    obtain ⟨j,rfl⟩ := v
    exact ⟨j,rfl⟩

private theorem translate (T S : Finset (Fin N)) :
    schubertLe (labels T) (labels S) ↔ sameLengthBelow N T S := by
  have v : schubertLe (labels T) (labels S) ↔ listLe (ordered T) (ordered S) := by
    constructor
    · rintro ⟨l,r,h,u,k,w,b⟩
      have h₁ := ((inc_iff l).mp h).eq_of_mem_iff (sortOK T) (fun x => (u x).trans (inSort T x).symm)
      have h₂ := ((inc_iff r).mp k).eq_of_mem_iff (sortOK S) (fun x => (w x).trans (inSort S x).symm)
      exact h₁ ▸ h₂ ▸ b
    · exact fun b => ⟨_,_,(inc_iff _).mpr (sortOK T),inSort T,
        (inc_iff _).mpr (sortOK S),inSort S,b⟩
  rw [v,lists,sameLengthBelow]
  by_cases e : T.card = S.card
  · rw [dif_pos e]
    constructor
    · rintro ⟨_,p⟩ i
      have h := p i.val (by simpa [ordered] using i.isLt) (by simpa [ordered,← e] using i.isLt)
      simp only [ordered,List.getElem_ofFn,label,Nat.add_le_add_iff_right,orderEmbOfFin_apply] at h
      rw [Fin.le_def,orderEmbOfFin_apply,orderEmbOfFin_apply]
      exact h
    · intro p
      refine ⟨by simp [ordered,e],?_⟩
      intro i h g
      have u := p ⟨i,by simpa [ordered] using h⟩
      rw [Fin.le_def,orderEmbOfFin_apply,orderEmbOfFin_apply] at u
      simp only [ordered,List.getElem_ofFn,label,Nat.add_le_add_iff_right,orderEmbOfFin_apply]
      exact u
  · simp [ordered,e]

private theorem label_inj : Function.Injective (label (N := N)) := by
  intro x y h
  exact Fin.ext (Nat.add_right_cancel h)

private theorem rangeLabels (T : Finset (Fin N)) : labels T ⊆ Icc 1 N := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_Icc.mpr ⟨Nat.succ_pos _,i.isLt⟩

private theorem ofLabels (U : Finset ℕ) (h : U ⊆ Icc 1 N) :
    ∃ T : Finset (Fin N), labels T = U := by
  refine ⟨univ.filter (fun i : Fin N => label i ∈ U),?_⟩
  ext x
  rw [labels,mem_image]
  constructor
  · rintro ⟨i,m,rfl⟩
    exact (mem_filter.mp m).2
  · intro p
    obtain ⟨a,b⟩ := mem_Icc.mp (h p)
    let j : Fin N := ⟨x-1,by omega⟩
    have e : label j = x := by simp only [j,label]; omega
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,e.symm ▸ p⟩,e⟩

private theorem sameVec (T : Finset (Fin N)) :
    Audit.A1640s11.basisVec N (labels T) = basisVec T := by
  funext j
  change (if label j ∈ T.image label then (1 : ℝ) else 0) = _
  simp [label_inj.eq_iff,basisVec]

private theorem samePoly (M : FinMatroid N) (F : Set (Finset ℕ))
    (h : ∀ T : Finset (Fin N), isBasis M T ↔ labels T ∈ F)
    (sub : ∀ U ∈ F, U ⊆ Icc 1 N) :
    Audit.A1640s11.matroidPolytope N F = matroidPolytope M := by
  unfold Audit.A1640s11.matroidPolytope matroidPolytope
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨U,m,rfl⟩
    obtain ⟨T,rfl⟩ := ofLabels U (sub U m)
    exact ⟨T,(h T).mpr m,sameVec T⟩
  · rintro ⟨T,m,rfl⟩
    exact ⟨_,(h T).mp m,sameVec T⟩

private theorem uniformBasis {k : ℕ} (hk : k ≤ N) (T : Finset (Fin N)) :
    isBasis (uniformMatroid k N) T ↔ T.card = k := by
  constructor
  · rintro ⟨u,v⟩
    refine le_antisymm u (le_of_not_gt ?_)
    intro g
    obtain ⟨J,_,z⟩ := exists_subset_card_eq
      (show k ≤ (univ : Finset (Fin N)).card by simpa using hk)
    obtain ⟨i,p,q⟩ := (uniformMatroid k N).exchange u (show J.card ≤ k from z.le) (g.trans_eq z.symm)
    have e := v _ q (subset_insert i T)
    exact (mem_sdiff.mp p).2 (e ▸ mem_insert_self i T)
  · intro z
    refine ⟨z.le,?_⟩
    intro I m u
    exact (eq_of_subset_of_card_le u (le_trans (show I.card ≤ k from m) z.symm.le)).symm

private theorem uniformPoly {k : ℕ} (hk : k ≤ N) :
    Audit.A1640s11.matroidPolytope N (uniformBases k N) =
      matroidPolytope (uniformMatroid k N) := by
  refine samePoly _ _ ?_ ?_
  case refine_2 => exact fun _ p => p.1
  intro T
  rw [uniformBasis hk]
  change _ ↔ labels T ⊆ Icc 1 N ∧ (T.image label).card = k
  rw [card_image_of_injective _ label_inj,and_iff_right (rangeLabels T)]

private theorem schubertPoly (S : Finset (Fin N)) :
    Audit.A1640s11.matroidPolytope N (schubertBases N (labels S)) =
      matroidPolytope (schubertMatroid N S) := by
  refine samePoly _ _ ?_ ?_
  case refine_2 => exact fun _ p => p.1
  intro T
  change _ ↔ labels T ⊆ Icc 1 N ∧ schubertLe (labels T) (labels S)
  rw [basis,translate,and_iff_right (rangeLabels T)]

private theorem sameCount (P : Set (Fin N → ℝ)) (t : ℕ) :
    Audit.A1640s11.ehrhartCount N P t = ehrhartCount P t := by
  let Z : (Fin N → ℤ) → (Fin N → ℝ) := fun z j => ↑(z j)
  have inj : Function.Injective Z := by
    intro u v h
    funext i
    exact_mod_cast (show (u i : ℝ) = (v i : ℝ) from congrFun h i)
  unfold Audit.A1640s11.ehrhartCount ehrhartCount
  rw [← Set.ncard_image_of_injective _ inj]
  apply congrArg Set.ncard
  ext y
  constructor
  · rintro ⟨⟨x,h,rfl⟩,g⟩
    change ∀ j : Fin N, ∃ z : ℤ, ((t : ℝ) • x) j = (z : ℝ) at g
    choose z hz using g
    exact ⟨z,⟨x,h,fun j => (hz j).symm⟩,funext (fun j => (hz j).symm)⟩
  · rintro ⟨z,⟨x,h,g⟩,rfl⟩
    exact ⟨⟨x,h,funext (fun j => (g j).symm)⟩,fun j => ⟨z j,rfl⟩⟩

private theorem runHead (n : ℕ) (b : Bool) (l : List Bool) (i : ℕ) :
    listGetBool (List.replicate n b ++ l) i =
      if i < n then b else listGetBool l (i - n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    cases i with
    | zero => simp [List.replicate_succ,listGetBool]
    | succ i => simp [List.replicate_succ,listGetBool,ih]

private theorem notch (a b c d : ℕ) : setFromSeq [a,b,c,d] = labels (notchedSet a b c d) := by
  ext j
  rw [setFromSeq,mem_filter,mem_Icc,labels,mem_image]
  simp only [listSum,indicatorFromSeq, Bool.not_false, Bool.not_true,
     runHead, listGetBool,notchedSet,mem_filter,mem_univ,true_and,label]
  constructor
  · rintro ⟨h,p⟩
    refine ⟨⟨j-1,by omega⟩,?_,by simp; omega⟩
    simp only
    split_ifs at p <;> first | contradiction | omega
  · rintro ⟨i,m,rfl⟩
    refine ⟨by omega,?_⟩
    split_ifs <;> first | rfl | omega

open Audit.A1640s11 (ehrhartSeq ehrhartPan ehrhartUniform)

private theorem seqBridge (a b c d t : ℕ) :
    ehrhartSeq [a,b,c,d] t = ehrhartCount (matroidPolytope (notchedMatroid a b c d)) t := by
  have e : listSum [a,b,c,d] = a+b+c+d := by simp [listSum, Nat.add_assoc]
  unfold ehrhartSeq
  rw [e,notch,schubertPoly,sameCount]
  rfl

private theorem panBridge (a b t : ℕ) :
    ehrhartPan (b+1) (a+b) (a+b+2) t =
      ehrhartCount (matroidPolytope (notchedMatroid a b 1 1)) t := by
  have e : [a+b+1-(b+1),b+1-1,a+b+2-(a+b)-1,1] = [a,b,1,1] := by
    rw [show a+b+1-(b+1) = a by omega, show b+1-1 = b by omega,
        show a+b+2-(a+b)-1 = 1 by omega]
  unfold ehrhartPan panhandleBases
  rw [e,notch,schubertPoly,sameCount]
  rfl

private theorem uniBridge (a b t : ℕ) :
    ehrhartUniform b (a+b+1) t =
      ehrhartCount (matroidPolytope (uniformMatroid b (a+b+1))) t := by
  unfold ehrhartUniform
  rw [uniformPoly (show b ≤ a+b+1 by omega),sameCount]

private theorem lift (a b t u v : ℕ) :
    ((u : ℚ) = (((a : ℚ)+1) / ((a : ℚ)+b+1) * t + 1) * v) ↔
      ((u : ℝ) = (((a : ℝ)+1) / ((a : ℝ)+b+1) * t + 1) * v) := by
  rw [← Rat.cast_inj (α := ℝ)]
  push_cast <;> rfl

theorem solution : Audit.A1640.claim_11 ↔ Audit.A1640s11.claim_1 := by
  constructor
  · intro h a b t ha hb ht
    obtain ⟨u,v⟩ := h a b t ha hb ht
    rw [panBridge,seqBridge,uniBridge,← lift]
    exact ⟨by exact_mod_cast u,v⟩
  · intro h a b t ha hb ht
    specialize h a b t ha hb ht
    rw [panBridge,seqBridge,uniBridge,← lift] at h
    exact ⟨by exact_mod_cast h.1,h.2⟩

end Sub.S1640s11
