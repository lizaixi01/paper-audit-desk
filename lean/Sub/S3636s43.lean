import Mathlib
import Audit.A3636
import Audit.A3636s43

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s43

open Audit.A3636 Audit.A3636s43 Finset Matrix
variable {V E : Type} [Fintype V] [Fintype E]

-- For an incidence matrix all its entries are 0 or units. The absolute
-- overlap of two distinct rows detects whether there is a common column.
private theorem val_abs {x : ℝ} (h : sgEntry x) :
    |x| = (if x ≠ 0 then 1 else 0) := by
  rcases h with h|(h|h) <;> simp [h]

private theorem val_sq {x : ℝ} (h : sgEntry x) : |x| * |x| = |x| := by
  rcases h with h|(h|h) <;> norm_num [h]

private theorem deg_formula {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) (i : V) :
    sgDeg A i = ∑ e, |H i e| := by
  classical
  have h₁ : ∀ j, (∑ e, |H i e| * |H j e|) =
      |A i j| + if i = j then ∑ e, |H i e| else 0 := by
    intro j
    by_cases he : i = j
    · subst j
      simp only [h.1.1 i,abs_zero,zero_add,if_true]
      exact sum_congr rfl (fun e _ => val_sq (h.2.1 i e))
    · simpa only [if_neg he,add_zero] using (h.2.2.2 i j he).1
  have hs := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => h₁ j)
  rw [sum_comm, sum_add_distrib] at hs
  simp only [← Finset.mul_sum, h.2.2.1, ← Finset.sum_mul, sum_ite_eq, mem_univ, if_true] at hs
  unfold sgDeg
  linarith

private theorem overlap {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H)
    {i j : V} (hij : i ≠ j) :
    ((univ : Finset E).filter (fun e => H i e ≠ 0 ∧ H j e ≠ 0)).card =
      if A i j ≠ 0 then 1 else 0 := by
  have hu := (h.2.2.2 i j hij).1
  have eq (e : E) : |H i e| * |H j e| = (if H i e ≠ 0 ∧ H j e ≠ 0 then (1:ℝ) else 0) := by
    rw [val_abs (h.2.1 i e),val_abs (h.2.1 j e)]
    split_ifs <;> simp_all only [mul_zero,zero_mul,one_mul] <;> tauto
  simp only [eq,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at hu
  rw [val_abs (h.1.2.2 i j)] at hu
  exact_mod_cast hu

private theorem unique_adj {A B : SgM V} {H : Matrix V E ℝ}
    (h : sgInc A H) (g : sgInc B H) : A = B := by
  classical
  ext i j
  by_cases hi : i = j
  · subst j;rw [h.1.1,g.1.1]
  by_cases hs : ∃ e, H i e ≠ 0 ∧ H j e ≠ 0
  · obtain ⟨e,he,he'⟩ := hs
    exact neg_injective (((h.2.2.2 i j hi).2 e he he').symm.trans ((g.2.2.2 i j hi).2 e he he'))
  · have he : ((univ : Finset E).filter (fun e => H i e ≠ 0 ∧ H j e ≠ 0)) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun e h => hs ⟨e,(mem_filter.mp h).2⟩
    have ha := overlap h hi
    have hb := overlap g hi
    rw [he,card_empty] at ha hb
    split_ifs at ha hb <;> simp_all

variable {n m : ℕ} {l r : Fin m → Fin n} {s : Fin m → ℤ} {K : Matrix (Fin n) (Fin m) ℤ}

private def Joins (x y i j : Fin n) :=
  (x = i ∧ y = j) ∨ (x = j ∧ y = i)

private def SimpleEnds (l r : Fin m → Fin n) : Prop :=
  ∀ e f, Joins (l e) (r e) (l f) (r f) → e = f

private noncomputable def embedZ {X Y : Type} (K : Matrix X Y ℤ) : Matrix X Y ℝ :=
  Matrix.of fun i e => (K i e : ℝ)

private theorem endpoint {i : Fin n} {e : Fin m} (h : IsIncidence l r s K) :
    (embedZ K i e ≠ 0) ↔ i = l e ∨ i = r e := by
  constructor
  · intro he
    by_contra! ho
    exact he (by simp [embedZ,(h.1 _ _).1 ho])
  · intro he
    rcases (h.1 _ _).2 he with hz|hz <;> simp [embedZ,hz]

private theorem two_rows (h : IsIncidence l r s K) {i j : Fin n} (hij : i ≠ j) (e : Fin m) :
    (embedZ K i e ≠ 0 ∧ embedZ K j e ≠ 0) ↔ Joins (l e) (r e) i j := by
  rw [endpoint h,endpoint h]
  unfold Joins
  grind

private theorem adj_entry (u : SimpleEnds l r) (s : Fin m → ℤ) {i j : Fin n}
    {e : Fin m} (he : Joins (l e) (r e) i j) : signedAdjacency l r s i j = s e := by
  unfold signedAdjacency
  unfold Joins at he
  rw [sum_eq_single e,if_pos he]
  · intro f _ hf
    apply if_neg
    intro hj
    exact hf (u f e (by unfold Joins at *;grind))
  · simp

private theorem adj_zero (s : Fin m → ℤ) {i j : Fin n}
    (he : ¬∃ e, Joins (l e) (r e) i j) : signedAdjacency l r s i j = 0 := by
  exact sum_eq_zero (fun e _ => if_neg fun p => he ⟨e,p⟩)

private theorem to_inc (ne : ∀ e, l e ≠ r e) (u : SimpleEnds l r) (hs : ∀ e, s e = 1 ∨ s e = -1)
    (h : IsIncidence l r s K) : sgInc (embedZ (signedAdjacency l r s)) (embedZ K) := by
  classical
  have en (i e) : sgEntry (embedZ K i e) := by
    by_cases hj : i = l e ∨ i = r e
    · rcases (h.1 i e).2 hj with hz|hz <;> norm_num [embedZ,hz,sgEntry,sgSign]
    · push Not at hj
      simp [sgEntry,embedZ,(h.1 i e).1 hj]
  refine ⟨⟨?_,?_,?_⟩,en,?_,?_⟩
  · intro i
    have hx : ¬∃ e, Joins (l e) (r e) i i := by
      rintro ⟨e,⟨ha,hb⟩|⟨ha,hb⟩⟩ <;> exact ne e (ha.trans hb.symm)
    simp [embedZ,adj_zero s hx]
  · intro i j
    simp only [embedZ,of_apply,signedAdjacency]
    congr 1
    apply sum_congr rfl
    intro e _
    simp only [or_comm]
  · intro i j
    by_cases he : ∃ e, Joins (l e) (r e) i j
    · obtain ⟨e,he⟩ := he
      rcases hs e with hz|hz <;> norm_num [embedZ,adj_entry u s he,hz,sgEntry,sgSign]
    · simp [embedZ,adj_zero s he,sgEntry]
  · intro e
    have hh (i) : |embedZ K i e| =
        (if i = l e then (1:ℝ) else 0) + (if i = r e then 1 else 0) := by
      have hn := ne e
      rw [val_abs (en i e)]
      simp only [endpoint h]
      split_ifs <;> first | norm_num; done | grind
    simp_rw [hh]
    rw [sum_add_distrib]
    norm_num
  · intro i j hij
    constructor
    · have he (e : Fin m) : |embedZ K i e| * |embedZ K j e| =
          if Joins (l e) (r e) i j then (1:ℝ) else 0 := by
        rw [← two_rows h hij e,val_abs (en i e),val_abs (en j e)]
        split_ifs <;> simp_all only [zero_mul,mul_zero,one_mul] <;> tauto
      simp_rw [he]
      by_cases ex : ∃ e, Joins (l e) (r e) i j
      · obtain ⟨e,hj⟩ := ex
        rw [sum_eq_single e]
        · rcases hs e with hz|hz <;> norm_num [hj,embedZ,adj_entry u s hj,hz]
        · intro f _ hf
          apply if_neg
          intro h'
          exact hf (u f e (by unfold Joins at hj h' ⊢;grind))
        · simp
      · rw [sum_eq_zero (fun e _ => if_neg fun h' => ex ⟨e,h'⟩)]
        simp [embedZ,adj_zero s ex]
    · intro e hi hj
      have he := (two_rows h hij e).mp ⟨hi,hj⟩
      have he' := adj_entry u s he
      simp only [embedZ,of_apply,he']
      have hh := congrArg (Int.cast (R := ℝ)) (h.2 e)
      push_cast at hh
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact hh
      · rwa [mul_comm]

-- Casting the signed matrices to reals preserves the Laplacian and row products.
private theorem matrix_iff (ne : ∀ e, l e ≠ r e) (u : SimpleEnds l r)
    (hs : ∀ e, s e = 1 ∨ s e = -1) (h : IsIncidence l r s K) :
    K * K.transpose = signedLaplacian l r s ↔
      embedZ K * (embedZ K).transpose = sgL (embedZ (signedAdjacency l r s)) := by
  have hi := to_inc ne u hs h
  have hd (i : Fin n) : sgDeg (embedZ (signedAdjacency l r s)) i = (signedDegree l r i : ℝ) := by
    rw [deg_formula hi]
    unfold signedDegree
    rw [Int.cast_sum]
    apply sum_congr rfl
    intro e _
    rw [val_abs (hi.2.1 i e)]
    simp only [endpoint h]
    by_cases hc : l e = i ∨ r e = i
    · simpa [eq_comm,hc] using (show i = l e ∨ i = r e by grind)
    · have hn : ¬(i = l e ∨ i = r e) := by grind
      simp only [if_neg hc,if_neg hn,Int.cast_zero]
  have hd' : embedZ (signedDegreeMatrix l r) = sgD (embedZ (signedAdjacency l r s)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      change ((signedDegreeMatrix l r i i : ℤ) : ℝ) = _
      simp [signedDegreeMatrix,sgD,hd]
    · simp [embedZ,signedDegreeMatrix,sgD,hij]
  have hl : embedZ (signedLaplacian l r s) = sgL (embedZ (signedAdjacency l r s)) := by
    unfold sgL
    rw [← hd']
    ext i j
    simp only [Matrix.sub_apply,embedZ,of_apply,signedLaplacian,Int.cast_sub]
  have he : embedZ (K * K.transpose) = embedZ K * (embedZ K).transpose := by
    ext i j
    simp [embedZ,Matrix.mul_apply]
  rw [← he,← hl]
  constructor
  · exact fun hh => congrArg embedZ hh
  · intro hh
    ext i j
    exact Int.cast_injective (α := ℝ) (congrFun (congrFun hh i) j)

private theorem int_entry {x : ℝ} (hx : sgEntry x) :
    ∃ z : ℤ, (z : ℝ) = x ∧ (x ≠ 0 → z = 1 ∨ z = -1) := by
  rcases hx with h|(h|h)
  · exact ⟨0,by simp [h],by simp [h]⟩
  · exact ⟨1,by simp [h],fun _ => Or.inl rfl⟩
  · exact ⟨-1,by simp [h],fun _ => Or.inr rfl⟩

-- The two nonzero rows of every column recover its endpoints. A second
-- common column for the same pair would contradict the overlap count.
private theorem from_finite (h : Audit.A3636s43.claim_1)
    (A : SgM (Fin n)) (H : Matrix (Fin n) (Fin m) ℝ) (hi : sgInc A H) :
    H * H.transpose = sgL A := by
  classical
  have pair (e : Fin m) : ∃ x y : Fin n, x ≠ y ∧
      ∀ i, H i e ≠ 0 ↔ i = x ∨ i = y := by
    have he : (univ.filter fun i => H i e ≠ 0).card = 2 := by
      have hs := hi.2.2.1 e
      simp only [fun i => val_abs (hi.2.1 i e),← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_one] at hs
      exact_mod_cast hs
    obtain ⟨x,y,hxy,hh⟩ := card_eq_two.mp he
    refine ⟨x,y,hxy,fun i => ?_⟩
    have hz : i ∈ (univ.filter fun i => H i e ≠ 0) ↔ i ∈ ({x,y} : Finset (Fin n)) := by rw [hh]
    simpa only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton] using hz
  choose a b ne ends using pair
  have u : SimpleEnds a b := by
    intro e f hef
    have ha := overlap hi (ne f)
    have he : ((univ : Finset (Fin m)).filter fun t => H (a f) t ≠ 0 ∧ H (b f) t ≠ 0).card ≤ 1 := by
      rw [ha]
      split <;> omega
    apply card_le_one.mp he e _ f _
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [ends,ends]
      unfold Joins at hef
      grind
    · exact mem_filter.mpr ⟨mem_univ _, (ends f _).mpr (Or.inl rfl),(ends f _).mpr (Or.inr rfl)⟩
  choose z hz zu using fun i e => int_entry (hi.2.1 i e)
  let L : Matrix (Fin n) (Fin m) ℤ := Matrix.of z
  have hL : embedZ L = H := by ext i e; exact hz i e
  let t : Fin m → ℤ := fun e => -(z (a e) e * z (b e) e)
  have ht (e) : t e = 1 ∨ t e = -1 := by
    have ha := zu _ _ ((ends e (a e)).mpr (Or.inl rfl))
    have hb := zu _ _ ((ends e (b e)).mpr (Or.inr rfl))
    rcases ha with ha|ha <;> rcases hb with hb|hb <;> norm_num [t,ha,hb]
  have hk : IsIncidence a b t L := by
    refine ⟨fun i e => ⟨?_,fun hv => zu i e ((ends e i).mpr hv)⟩,fun e => ?_⟩
    · intro ho
      have hzero : H i e = 0 := by by_contra hn; exact (not_or.mpr ho) ((ends e i).mp hn)
      exact Int.cast_injective (α := ℝ) ((hz i e).trans (by simp [hzero]))
    · simp [t,L]
  have hg := to_inc ne u ht hk
  have hw := (matrix_iff ne u ht hk).mp (h n m a b t L ne u ht hk)
  rw [hL] at hw hg
  rwa [unique_adj hg hi] at hw

theorem solution : Audit.A3636.claim_43 ↔ Audit.A3636s43.claim_1 := by
  constructor
  · intro h n m l r s K ne u hs hk
    exact (matrix_iff ne u hs hk).mpr (h _ _ _ _ (to_inc ne u hs hk))
  · intro h V E ft de fe A H hi
    classical
    let f := (Fintype.equivFin V).symm
    let g := (Fintype.equivFin E).symm
    let B : SgM (Fin (Fintype.card V)) := Matrix.of fun i j => A (f i) (f j)
    let K : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card E)) ℝ :=
      Matrix.of fun i j => H (f i) (g j)
    have hb : sgInc B K := by
      refine ⟨⟨fun i => hi.1.1 _,fun i j => hi.1.2.1 _ _,fun i j => hi.1.2.2 _ _⟩,
        fun i e => hi.2.1 _ _,?_,?_⟩
      · intro e
        exact (f.sum_comp (fun v => |H v (g e)|)).trans (hi.2.2.1 (g e))
      · intro i j hij
        obtain ⟨ha,hd⟩ := hi.2.2.2 (f i) (f j) (f.injective.ne hij)
        exact ⟨(g.sum_comp (fun e => |H (f i) e| * |H (f j) e|)).trans ha,fun e => hd (g e)⟩
    have hk := from_finite h B K hb
    ext x y
    obtain ⟨i,rfl⟩ := f.surjective x
    obtain ⟨j,rfl⟩ := f.surjective y
    have hd : sgD B i j = sgD A (f i) (f j) := by
      by_cases hij : i = j
      · subst j
        simp only [sgD,diagonal_apply_eq]
        exact f.sum_comp (fun x => |A (f i) x|)
      · rw [sgD,sgD,diagonal_apply_ne _ hij,diagonal_apply_ne _ (f.injective.ne hij)]
    have hh := congrFun (congrFun hk i) j
    rw [sgL,Matrix.sub_apply,hd,Matrix.mul_apply] at hh
    rw [sgL,Matrix.sub_apply,Matrix.mul_apply]
    exact (g.sum_comp (fun e => H (f i) e * H (f j) e)).symm.trans hh

end Sub.S3636s43
