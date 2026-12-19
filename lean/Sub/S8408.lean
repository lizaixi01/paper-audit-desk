import Mathlib
import Audit.A1640

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8408

open Audit.A1640 Finset
open scoped Classical

-- arXiv 2503.19621v3, Corollary 4.5. We work directly with
-- the subset expansion of the Tutte polynomial.
variable {N r a b : ℕ}

lemma extendPart (M : FinMatroid N) {I : Finset (Fin N)} (ind : M.indep I) :
    ∃ B ∈ basesFinset M, I ⊆ B := by
  let F := univ.filter (fun B => M.indep B ∧ I ⊆ B)
  have mem : I ∈ F := mem_filter.mpr ⟨mem_univ _,ind,Subset.rfl⟩
  obtain ⟨B,m,largest⟩ := exists_max_image F card ⟨I,mem⟩
  obtain ⟨_,ok,sub⟩ := mem_filter.mp m
  refine ⟨B,mem_filter.mpr ⟨mem_univ _,ok,?_⟩,sub⟩
  intro J good sup
  exact (eq_of_subset_of_card_le sup (largest J
    (mem_filter.mpr ⟨mem_univ _,good,sub.trans sup⟩))).symm

lemma rankLower (M : FinMatroid N) {I T : Finset (Fin N)} (sub : I ⊆ T) (ind : M.indep I) :
    I.card ≤ matroidRankFun M T := by
  obtain ⟨B,mem,incl⟩ := extendPart M ind
  exact (card_le_card (subset_inter sub incl)).trans
    (Finset.le_sup (f := fun B => (T ∩ B).card) mem)

lemma realizeRank (M : FinMatroid N) (T : Finset (Fin N)) :
    ∃ I ⊆ T, M.indep I ∧ I.card = matroidRankFun M T := by
  obtain ⟨B,hB,_⟩ := extendPart M M.empty_indep
  obtain ⟨C,hC,maxC⟩ := exists_max_image (basesFinset M) (fun B => (T ∩ B).card) ⟨B,hB⟩
  have good : M.indep (T ∩ C) := M.subset_indep inter_subset_right (mem_filter.mp hC).2.1
  exact ⟨T ∩ C,inter_subset_left,good,le_antisymm (rankLower M inter_subset_left good)
    (Finset.sup_le maxC)⟩

lemma rankBound (M : FinMatroid N) (T : Finset (Fin N)) :
    matroidRankFun M T ≤ T.card := by
  obtain ⟨I,hI,_,e⟩ := realizeRank M T
  exact e ▸ card_le_card hI

lemma uniformRank (k N : ℕ) (T : Finset (Fin N)) :
    matroidRankFun (uniformMatroid k N) T = min T.card k := by
  apply le_antisymm
  · obtain ⟨I,hI,h,e⟩ := realizeRank (uniformMatroid k N) T
    rw [← e]
    exact le_min (card_le_card hI) h
  · obtain ⟨I,hI,e⟩ := Finset.exists_subset_card_eq (min_le_left T.card k)
    rw [← e]
    exact rankLower _ hI (show I.card ≤ k from e.le.trans (min_le_right _ _))

def stripe (N a b : ℕ) : Finset (Fin N) :=
  univ.filter (fun i => a ≤ i.val % (a+b))

def blocks (N a b : ℕ) := schubertMatroid N (stripe N a b)

lemma allRank (N a b : ℕ) : matroidRank (blocks N a b) = (stripe N a b).card := by
  apply le_antisymm
  · obtain ⟨I,_,hI,e⟩ := realizeRank (blocks N a b) univ
    rw [matroidRank,← e]
    cases N with
    | zero => rw [Subsingleton.elim I (stripe 0 a b)]
    | succ N =>
      have h := hI (0 : Fin (N+1))
      simpa using h
  · exact rankLower _ (subset_univ _) (fun _ => le_rfl)

def combine (U : Finset (Fin r)) (V : Finset (Fin N)) : Finset (Fin (r+N)) :=
  (U.disjSum V).map finSumFinEquiv.toEmbedding

noncomputable def splitEquiv (r N : ℕ) :
    Finset (Fin r) × Finset (Fin N) ≃ Finset (Fin (r+N)) :=
  Finset.sumEquiv.symm.toEquiv.trans finSumFinEquiv.finsetCongr

lemma combineLeft (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin r) :
    i.castAdd N ∈ combine U V ↔ i ∈ U := by
  rw [combine,mem_map_equiv,← finSumFinEquiv_apply_left,Equiv.symm_apply_apply,inl_mem_disjSum]

lemma combineRight (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin N) :
    i.natAdd r ∈ combine U V ↔ i ∈ V := by
  rw [combine,mem_map_equiv,← finSumFinEquiv_apply_right,Equiv.symm_apply_apply,inr_mem_disjSum]

lemma cardCombine (U : Finset (Fin r)) (V : Finset (Fin N)) :
    (combine U V).card = U.card + V.card := by rw [combine,card_map,card_disjSum]

lemma subCombine {U U' : Finset (Fin r)} {V V' : Finset (Fin N)} :
    combine U V ⊆ combine U' V' ↔ U ⊆ U' ∧ V ⊆ V' := by
  constructor
  · intro h
    exact ⟨fun i hi => (combineLeft _ _ _).mp (h ((combineLeft _ _ _).mpr hi)),
      fun i hi => (combineRight _ _ _).mp (h ((combineRight _ _ _).mpr hi))⟩
  · rintro ⟨h₁,h₂⟩ i
    induction i using Fin.addCases with
    | left i => rw [combineLeft,combineLeft];exact fun hi => h₁ hi
    | right i => rw [combineRight,combineRight];exact fun hi => h₂ hi

lemma stripeStep (N a b : ℕ) : stripe (a+b+N) a b =
    combine (stripe (a+b) a b) (stripe N a b) := by
  ext i
  induction i using Fin.addCases with
  | left i => rw [combineLeft]; simp [stripe]
  | right i =>
    rw [combineRight]
    simp only [stripe,mem_filter,mem_univ,true_and,Fin.val_natAdd]
    rw [Nat.add_mod_left]

lemma stripeBlock (a b : ℕ) : (stripe (a+b) a b).card = b := by
  calc
    _ = ∑ i : Fin (a+b), if a ≤ i.val then (1:ℕ) else 0 := by
      rw [stripe,Finset.sum_boole,Nat.cast_id]
      congr 1
      ext i
      rw [mem_filter,mem_filter,Nat.mod_eq_of_lt i.isLt]
    _ = b := by
      rw [Fin.sum_univ_eq_sum_range (fun i => if a ≤ i then (1:ℕ) else 0),sum_boole]
      have e : (range (a+b)).filter (fun i => a ≤ i) = Ico a (a+b) := by
        ext i; simp [and_comm]
      rw [e,Nat.card_Ico]
      simp

lemma stripeSize (n a b : ℕ) : (stripe (n*(a+b)) a b).card = n*b := by
  induction n with
  | zero => simp [stripe]
  | succ n ih =>
    rw [Nat.succ_mul,add_comm (n*(a+b)),stripeStep,cardCombine,stripeBlock,ih,Nat.succ_mul,add_comm]

lemma frontRows (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin r) :
    ((combine U V).filter (fun x => i.castAdd N ≤ x)).card =
      (U.filter (fun x => i ≤ x)).card + V.card := by
  rw [← cardCombine]
  congr 1
  ext x
  induction x using Fin.addCases with
  | left x => simp only [mem_filter,combineLeft,Fin.le_def,Fin.val_castAdd]
  | right x =>
    rw [mem_filter,combineRight,combineRight,and_iff_left_iff_imp]
    intro _
    simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd]
    omega

lemma backRows (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin N) :
    ((combine U V).filter (fun x => i.natAdd r ≤ x)).card =
      (V.filter (fun x => i ≤ x)).card := by
  have e : (combine U V).filter (fun x => i.natAdd r ≤ x) =
      combine (∅ : Finset (Fin r)) (V.filter (fun x => i ≤ x)) := by
    ext x
    induction x using Fin.addCases with
    | left x =>
      simp only [mem_filter,combineLeft,notMem_empty,iff_false,Fin.le_def,
        Fin.val_castAdd,Fin.val_natAdd]
      omega
    | right x => simp only [mem_filter,combineRight,Fin.natAdd_le_natAdd_iff]
  rw [e,cardCombine,card_empty,zero_add]

lemma independentBlock (ha : 0 < a) (U : Finset (Fin (a+b))) (V : Finset (Fin N)) :
    (blocks (a+b+N) a b).indep (combine U V) ↔
    (blocks N a b).indep V ∧ U.card+V.card ≤ b+(stripe N a b).card := by
  change (∀ i : Fin (a+b+N), ((combine U V).filter (fun x => i ≤ x)).card ≤
    ((stripe (a+b+N) a b).filter (fun x => i ≤ x)).card) ↔ _
  rw [stripeStep]
  constructor
  · intro h
    constructor
    · intro i
      have e := h (i.natAdd (a+b))
      rw [backRows,backRows] at e
      exact e
    · have e := h ⟨0,by omega⟩
      simpa only [Fin.le_def,Nat.zero_le, filter_true,cardCombine,stripeBlock] using e
  · rintro ⟨h,c⟩ i
    induction i using Fin.addCases with
    | right i =>
      rw [backRows,backRows]
      exact h i
    | left i =>
      rw [frontRows,frontRows]
      by_cases hi : i.val < a
      · have keep : (stripe (a+b) a b).filter (fun x => i ≤ x) = stripe (a+b) a b := by
          apply filter_true_of_mem
          intro x hx
          have hax := (mem_filter.mp hx).2
          rw [Nat.mod_eq_of_lt x.isLt] at hax
          exact hi.le.trans hax
        rw [keep,stripeBlock]
        exact (Nat.add_le_add_right (card_filter_le _ _) _).trans c
      · have sub : U.filter (fun x => i ≤ x) ⊆
            (stripe (a+b) a b).filter (fun x => i ≤ x) := by
          intro x hx
          have hix := (mem_filter.mp hx).2
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hix⟩
          rw [Nat.mod_eq_of_lt x.isLt]
          exact (Nat.le_of_not_gt hi).trans hix
        have hv : V.card ≤ (stripe N a b).card :=
          (rankLower (blocks N a b) (subset_univ _) h).trans (allRank N a b).le
        exact Nat.add_le_add (card_le_card sub) hv

lemma blockRank (ha : 0 < a) (U : Finset (Fin (a+b))) (V : Finset (Fin N)) :
    matroidRankFun (blocks (a+b+N) a b) (combine U V) =
      min (U.card + matroidRankFun (blocks N a b) V) (b+(stripe N a b).card) := by
  apply le_antisymm
  · obtain ⟨I,sub,hI,e⟩ := realizeRank (blocks (a+b+N) a b) (combine U V)
    obtain ⟨⟨u,v⟩,h⟩ := (splitEquiv (a+b) N).surjective I
    change combine u v = I at h
    subst I
    rw [← e,cardCombine]
    rw [subCombine] at sub
    rw [independentBlock ha] at hI
    exact le_min (Nat.add_le_add (card_le_card sub.1) (rankLower _ sub.2 hI.1)) hI.2
  · obtain ⟨v,sub,hv,e⟩ := realizeRank (blocks N a b) V
    have h : v.card ≤ (stripe N a b).card :=
      (rankLower (blocks N a b) (subset_univ _) hv).trans (allRank N a b).le
    let c := min (U.card + v.card) (b + (stripe N a b).card)
    obtain ⟨u,hu,l⟩ := exists_subset_card_eq (show c-v.card ≤ U.card by unfold c;omega)
    have hc : u.card+v.card = c := by unfold c at *;omega
    rw [← e,show min (U.card+v.card) (b+(stripe N a b).card) = (combine u v).card from
      (cardCombine u v).trans hc |>.symm]
    exact rankLower _ (subCombine.mpr ⟨hu,sub⟩) ((independentBlock ha _ _).mpr
      ⟨hv,hc.le.trans (min_le_right _ _)⟩)

abbrev State13 := ℕ × ℕ
abbrev Ring13 := MvPolynomial (Fin 2) ℚ
abbrev Op13 := Module.End Ring13 (State13 → Ring13)

-- The two state coordinates are corank and nullity. A positive
-- increment creates capacity. Negative increments consume capacity
-- before putting their excess into the second coordinate.
def shift13 (t : ℤ) (s : State13) : State13 :=
  ((s.1 + t : ℤ).toNat, s.2 + (-(s.1 + t : ℤ)).toNat)

def independent13 (t : ℤ) (s : State13) : State13 :=
  (s.1+t.toNat,s.2+(-t).toNat)

noncomputable def act13 (f : State13 → State13) : Op13 where
  toFun h := fun s => h (f s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def walk13 (t : ℤ) := act13 (shift13 t)
noncomputable def add13 (t : ℤ) := act13 (independent13 t)

lemma walkZero : walk13 0 = 1 := by
  apply LinearMap.ext
  intro g
  funext s
  change g (shift13 0 s) = g s
  congr 1
  apply Prod.ext <;> simp [shift13]

lemma addZero : add13 0 = 1 := by
  apply LinearMap.ext
  intro g
  funext s
  change g (independent13 0 s) = g s
  simp [independent13]

-- A two-step identity. For a nonnegative i compare the summands
-- in opposite order. For a negative i compare them in the same order.
lemma commute13 (i j : ℤ) :
    add13 i * walk13 j + walk13 j * walk13 i =
    walk13 j * add13 i + walk13 (i+j) := by
  apply LinearMap.ext
  intro g
  funext s
  change g (shift13 j (independent13 i s)) + g (shift13 i (shift13 j s)) =
    g (independent13 i (shift13 j s)) + g (shift13 (i+j) s)
  by_cases h : 0 ≤ i
  · rw [add_comm]
    congr 2 <;> apply Prod.ext <;> simp only [shift13,independent13] <;> omega
  · congr 2 <;> apply Prod.ext <;> simp only [shift13,independent13] <;> omega

def delta13 (a b n : ℕ) (T : Finset (Fin (n*(a+b)))) : ℤ :=
  (↑(n*b) : ℤ) - T.card

def d13 (b : ℕ) (U : Finset (Fin r)) : ℤ := (b : ℤ) - U.card

noncomputable def operators (a b n : ℕ) (f : ℤ → Op13) :=
  ∑ T : Finset (Fin (n*(a+b))), f (delta13 a b n T)

noncomputable def advance13 (a b : ℕ) : Op13 :=
  ∑ U : Finset (Fin (a+b)), walk13 (d13 b U)

noncomputable def pool13 (a b n : ℕ) := operators a b n walk13
noncomputable def apart13 (a b n : ℕ) := operators a b n add13

lemma operatorStep (a b n : ℕ) (f : ℤ → Op13) :
    operators a b (n+1) f =
    ∑ U : Finset (Fin (a+b)), ∑ V : Finset (Fin (n*(a+b))),
      f (delta13 a b n V + d13 b U) := by
  unfold operators delta13 d13
  rw [Nat.succ_mul n (a+b),add_comm (n*(a+b)),
    ← Equiv.sum_comp (splitEquiv (a+b) (n*(a+b))),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro U _
  apply Finset.sum_congr rfl
  intro V _
  change f ((↑((n+1)*b) : ℤ) - (combine U V).card) = _
  rw [cardCombine,Nat.succ_mul,Nat.cast_add,Nat.cast_add]
  congr 1
  omega

lemma operatorCommute (a b n : ℕ) :
    apart13 a b n * advance13 a b + advance13 a b * pool13 a b n =
    advance13 a b * apart13 a b n + pool13 a b (n+1) := by
  unfold advance13 pool13 apart13
  rw [operatorStep,mul_sum,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro U _
  unfold operators
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact Finset.sum_congr rfl (fun V _ => commute13 _ _)

lemma operatorStart (a b : ℕ) : apart13 a b 0 = 1 ∧ pool13 a b 0 = 1 := by
  have e (f : ℤ → Op13) : operators a b 0 f = f 0 := by
    let T := Fin (0*(a+b))
    have : IsEmpty T := by unfold T;rw [zero_mul];infer_instance
    unfold operators
    rw [sum_eq_single_of_mem (∅ : Finset T) (mem_univ _)]
    · simp [delta13]
    · intro s _ hs
      exact (hs (Subsingleton.elim s ∅)).elim
  exact ⟨(e add13).trans addZero,(e walk13).trans walkZero⟩

lemma agreeZero (a b n : ℕ) (g : State13 → Ring13) :
    pool13 a b n g (0,0) = apart13 a b n g (0,0) := by
  simp only [pool13,apart13,operators,LinearMap.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro T _
  change g (shift13 _ (0,0)) = g (independent13 _ (0,0))
  simp [shift13,independent13]

-- Telescoping the operator identity gives a recurrence with one
-- boundary correction. The two boundary operators agree at (0,0).
noncomputable def rowSum {R : Type} [Ring R] (P : R) (U : ℕ → R) (n : ℕ) :=
  ∑ i ∈ range (n+1), P^(n-i) * U i

lemma rowStep {R : Type} [Ring R] (P : R) (U : ℕ → R) (n : ℕ) :
    rowSum P U (n+1) = P * rowSum P U n + U (n+1) := by
  unfold rowSum
  rw [sum_range_succ,Nat.sub_self,pow_zero,one_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i = n-i+1 by have := mem_range.mp hi;omega,pow_succ',mul_assoc]

lemma telescope13 {R : Type} [Ring R] (P : R) (U W : ℕ → R) (hu : U 0 = 1) (hw : W 0 = 1)
    (h : ∀ i, U i * P + P * W i = P * U i + W (i+1)) (n : ℕ) :
    rowSum P U n * P =
      rowSum P U (n+1) - P^(n+1) + W (n+1) - U (n+1) := by
  induction n with
  | zero =>
    have e := h 0
    simp only [hu,hw,one_mul,mul_one,zero_add] at e
    have h1 : W 1 = P := (add_left_cancel e).symm
    rw [rowStep,h1]
    simp [rowSum,hu]
  | succ n ih =>
    have step : U (n+1)*P = P*U (n+1) + W (n+1+1) - P*W (n+1) :=
      eq_sub_of_add_eq (h (n+1))
    rw [rowStep P U n,add_mul,mul_assoc,ih,step,rowStep P U (n+1),pow_succ' P (n+1),
      mul_sub,mul_add,mul_sub]
    abel

lemma rowAt {X R : Type} [CommRing R] (z : X) (P : Module.End R (X → R))
    (U W : ℕ → Module.End R (X → R)) (hu : U 0 = 1) (hw : W 0 = 1)
    (h : ∀ i, U i * P + P * W i = P * U i + W (i+1))
    (same : ∀ i f, W i f z = U i f z) (n : ℕ) (g : X → R) :
    rowSum P U n g z = (n+1) • (P^n) g z := by
  induction n generalizing g with
  | zero => simp [rowSum,hu]
  | succ n ih =>
    have tel := telescope13 P U W hu hw h n
    have e := congrArg (fun T : Module.End R (X → R) => T g z) tel
    simp only [LinearMap.sub_apply,LinearMap.add_apply,Pi.sub_apply,Pi.add_apply,
      same,add_sub_cancel_right] at e
    change rowSum P U n (P g) z = _ at e
    rw [ih] at e
    rw [pow_succ]
    rw [pow_succ] at e
    rw [succ_nsmul]
    exact sub_eq_iff_eq_add.mp e.symm

lemma evaluateRow (a b n : ℕ) (g : State13 → Ring13) :
    rowSum (advance13 a b) (apart13 a b) n g (0,0) =
    (n+1) • ((advance13 a b)^n) g (0,0) :=
  rowAt (0,0) _ _ _ (operatorStart a b).1 (operatorStart a b).2
    (operatorCommute a b) (agreeZero a b) n g

noncomputable def stats (a b : ℕ) (T : Finset (Fin N)) : State13 :=
  ((stripe N a b).card - matroidRankFun (blocks N a b) T,
    T.card - matroidRankFun (blocks N a b) T)

lemma statsCombine (ha : 0 < a) (U : Finset (Fin (a+b))) (V : Finset (Fin N)) :
    stats a b (combine U V) = shift13 (d13 b U) (stats a b V) := by
  have h := rankBound (blocks N a b) V
  have hn : matroidRankFun (blocks N a b) V ≤ (stripe N a b).card := by
    obtain ⟨I,_,hi,e⟩ := realizeRank (blocks N a b) V
    rw [← e]
    exact (rankLower (blocks N a b) (subset_univ _) hi).trans (allRank N a b).le
  unfold stats
  rw [blockRank ha,stripeStep,cardCombine,cardCombine,stripeBlock]
  apply Prod.ext <;> simp only [shift13,d13] <;> omega

lemma wordWalk (ha : 0 < a) (n : ℕ) (g : State13 → Ring13) :
    ((advance13 a b)^n) g (0,0) =
      ∑ T : Finset (Fin (n*(a+b))), g (stats a b T) := by
  induction n generalizing g with
  | zero =>
    let T := Fin (0*(a+b))
    have : IsEmpty T := by unfold T;rw [zero_mul];infer_instance
    rw [sum_eq_single_of_mem (∅ : Finset T) (mem_univ _)]
    · have ez : stripe (0*(a+b)) a b = ∅ := Subsingleton.elim _ _
      simp [ez,stats]
    · intro s _ hs
      exact (hs (Subsingleton.elim s ∅)).elim
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,ih,Nat.succ_mul n (a+b),add_comm (n*(a+b)),
      ← Equiv.sum_comp (splitEquiv (a+b) (n*(a+b))),Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro V _
    simp only [advance13,LinearMap.sum_apply,Finset.sum_apply]
    apply sum_congr rfl
    intro U _
    exact congrArg g (statsCombine ha U V).symm

noncomputable def encode (s : State13) : Ring13 :=
  (MvPolynomial.X 0 - 1)^s.1 * (MvPolynomial.X 1 - 1)^s.2

noncomputable def catT (a b n : ℕ) := tuttePoly (catalanMatroid n a b)
noncomputable def uniT (a b n : ℕ) := tuttePoly (uniformMatroid (n*b) (n*(a+b)))

lemma asCatalan (ha : 0 < a) (b n : ℕ) :
    ((advance13 a b)^n) encode (0,0) = catT a b n := by
  rw [wordWalk ha]
  unfold catT tuttePoly
  apply sum_congr rfl
  intro T _
  change encode (stats a b T) =
    (MvPolynomial.X 0-1)^(matroidRank (blocks (n*(a+b)) a b) - _) * _
  rw [allRank]
  rfl

lemma apartFactor (a b n : ℕ) : apart13 a b n encode = uniT a b n • encode := by
  let k := n*b
  have hk : n*b ≤ n*(a+b) := Nat.mul_le_mul_left n (Nat.le_add_left _ _)
  have rank : matroidRank (uniformMatroid (n*b) (n*(a+b))) = n*b := by
    rw [matroidRank,uniformRank,card_univ,Fintype.card_fin,min_eq_right hk]
  funext s
  simp only [apart13,operators,LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,uniT,tuttePoly,rank,uniformRank,sum_mul]
  apply sum_congr rfl
  intro T _
  change encode (independent13 (delta13 a b n T) s) = _
  have e : independent13 (delta13 a b n T) s =
      (s.1+(n*b - min T.card (n*b)), s.2+(T.card - min T.card (n*b))) := by
    apply Prod.ext <;> simp only [independent13,delta13] <;> omega
  rw [e]
  unfold encode
  simp only [pow_add]
  ring

lemma recurrence13 (ha : 0 < a) (b n : ℕ) :
    (n : Ring13) * catT a b n = ∑ i ∈ Icc 1 n, uniT a b i * catT a b (n-i) := by
  have e := (evaluateRow a b n encode).symm
  rw [asCatalan ha,succ_nsmul,nsmul_eq_mul,rowSum] at e
  simp only [LinearMap.sum_apply,Finset.sum_apply,mul_apply_eq_comp,apartFactor,
    map_smul,Pi.smul_apply,smul_eq_mul,asCatalan ha] at e
  have zero : uniT a b 0 = 1 := by
    have z := congrArg (fun T : Op13 => T encode (0,0)) (operatorStart a b).1
    simp only [apartFactor,Pi.smul_apply,smul_eq_mul] at z
    simpa [encode] using z
  have part : range (n+1) = insert 0 (Icc 1 n) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [part,sum_insert (by simp),zero,one_mul,Nat.sub_zero] at e
  exact add_left_cancel ((add_comm _ _).trans e)

-- The partition weights satisfy the same recurrence, obtained by
-- marking a part and removing one copy of it.
lemma sumParts {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ Icc 1 n, p.parts.count i * i = n := by
  have sub : p.parts.toFinset ⊆ Icc 1 n := by
    intro i hi
    have h := Multiset.mem_toFinset.mp hi
    exact mem_Icc.mpr ⟨p.parts_pos h,Nat.Partition.le_of_mem_parts h⟩
  calc
    _ = ∑ i ∈ p.parts.toFinset, p.parts.count i * i := by
      symm
      apply sum_subset sub
      intro i _ hi
      rw [Multiset.count_eq_zero_of_notMem (fun h => hi (Multiset.mem_toFinset.mpr h)),zero_mul]
    _ = p.parts.sum := by rw [Finset.sum_multiset_count];simp
    _ = n := p.parts_sum

lemma centralPos {n : ℕ} (p : Nat.Partition n) : 0 < zLambda p := by
  apply Finset.prod_pos
  intro i hi
  exact Nat.mul_pos (pow_pos (mem_Icc.mp hi).1 _) (Nat.factorial_pos _)

lemma centralInsert {n i : ℕ} (hi : i ∈ Icc 1 n)
    {p : Nat.Partition n} {q : Nat.Partition (n-i)} (he : p.parts = i ::ₘ q.parts) :
    zLambda p = zLambda q * (p.parts.count i * i) := by
  let f (s : Multiset ℕ) (j : ℕ) := j^(s.count j)*Nat.factorial (s.count j)
  have eq : zLambda q = ∏ j ∈ Icc 1 n, f q.parts j := by
    apply Finset.prod_subset
    · intro j hj
      simp only [mem_Icc] at hj ⊢
      omega
    · intro j hj hn
      have h : j ∉ q.parts := fun hmem => hn (mem_Icc.mpr
        ⟨q.parts_pos hmem,Nat.Partition.le_of_mem_parts hmem⟩)
      simp [Multiset.count_eq_zero_of_notMem h]
  have rest : (∏ j ∈ (Icc 1 n).erase i, f p.parts j) =
      ∏ j ∈ (Icc 1 n).erase i, f q.parts j := by
    apply prod_congr rfl
    intro j hj
    unfold f
    rw [he, Multiset.count_cons_of_ne (mem_erase.mp hj).1]
  change (∏ j ∈ Icc 1 n, f p.parts j) = _
  rw [eq,← prod_erase_mul _ (f p.parts) hi,← prod_erase_mul _ (f q.parts) hi,rest]
  rw [mul_assoc]
  congr 1
  unfold f
  rw [he,Multiset.count_cons_self,pow_succ,Nat.factorial_succ]
  ring

variable {R13 : Type} [CommRing R13]

noncomputable def partitionTerm (c : ℚ →+* R13) (U : ℕ → R13) {n : ℕ} (p : Nat.Partition n) :=
  c ((1:ℚ) / (zLambda p:ℚ)) * (p.parts.map U).prod

noncomputable def partitionSum (c : ℚ →+* R13) (U : ℕ → R13) (n : ℕ) :=
  ∑ p : Nat.Partition n, partitionTerm c U p

lemma markedTerm (c : ℚ →+* R13) (U : ℕ → R13) {n i : ℕ} (hi : i ∈ Icc 1 n)
    {p : Nat.Partition n} {q : Nat.Partition (n-i)} (he : p.parts = i ::ₘ q.parts) :
    ((p.parts.count i * i : ℕ) : R13) * partitionTerm c U p = U i * partitionTerm c U q := by
  have hn : 0 < p.parts.count i * i := Nat.mul_pos (by rw [he]; simp) (mem_Icc.mp hi).1
  have hp : (zLambda q:ℚ) ≠ 0 := by exact_mod_cast (centralPos q).ne'
  have hc : ((p.parts.count i * i:ℕ):ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ((p.parts.count i*i:ℕ):ℚ) * (1/(zLambda p:ℚ)) = 1/(zLambda q:ℚ) := by
    rw [centralInsert hi he,Nat.cast_mul (zLambda q)]
    field_simp
  have ee := congrArg c e
  rw [map_mul, map_natCast] at ee
  unfold partitionTerm
  rw [← mul_assoc,ee,he,Multiset.map_cons,Multiset.prod_cons]
  ring

lemma partRecurrence (c : ℚ →+* R13) (U : ℕ → R13) (n : ℕ) :
    (n:R13) * partitionSum c U n =
      ∑ i ∈ Icc 1 n, U i * partitionSum c U (n-i) := by
  have mark (p : Nat.Partition n) :
      (n:R13) * partitionTerm c U p =
      ∑ i ∈ Icc 1 n, ((p.parts.count i * i : ℕ) : R13) * partitionTerm c U p := by
    rw [← sum_mul,← Nat.cast_sum,sumParts]
  unfold partitionSum
  rw [mul_sum]
  simp_rw [mark]
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  let W (p : Nat.Partition n) := ((p.parts.count i * i : ℕ) : R13) * partitionTerm c U p
  let e := Nat.Partition.partitionWithPartEquiv (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  calc
    _ = ∑ p ∈ univ.filter (fun p : Nat.Partition n => i ∈ p.parts), W p := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro p _ hn
      have hp : i ∉ p.parts := fun h => hn (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [W,Multiset.count_eq_zero_of_notMem hp]
    _ = ∑ p : {p : Nat.Partition n // i ∈ p.parts}, W p.val :=
      Finset.sum_subtype _ (fun p => by simp) W
    _ = _ := by
      rw [mul_sum]
      exact Fintype.sum_equiv e _ _ fun p => markedTerm c U hi
        (by rw [show (e p).parts = _ from Nat.Partition.partitionWithPartEquiv_apply_parts
          (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 p,Multiset.cons_erase p.property])

lemma identifyTutte (ha : 0 < a) (b n : ℕ) :
    catT a b n = partitionSum MvPolynomial.C (uniT a b) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rw [← asCatalan ha]
      simp [partitionSum,partitionTerm,zLambda,encode]
    have hn : (n:Ring13) ≠ 0 := by exact_mod_cast h
    apply mul_left_cancel₀ hn
    rw [recurrence13 ha,partRecurrence]
    apply sum_congr rfl
    intro i hi
    rw [ih (n-i) (by have := mem_Icc.mp hi;omega)]

theorem prove_claim_13 : Audit.A1640.claim_13 := by
  intro n a b _ ha _
  exact identifyTutte ha b n

-- Whitney polynomial. Summing over proper flats leads to a strict
-- positivity constraint on the same sequence of block increments.
abbrev Ring20 := Polynomial ℚ
abbrev Op20 := Module.End Ring20 (ℕ → Ring20)

lemma rankTop (M : FinMatroid N) (T : Finset (Fin N)) :
    matroidRankFun M T ≤ matroidRank M := by
  obtain ⟨I,_,h,e⟩ := realizeRank M T
  rw [← e]
  exact rankLower _ (subset_univ _) h

lemma properFlat (M : FinMatroid N) {T : Finset (Fin N)} (h : isFlat M T) (ne : T ≠ univ) :
    matroidRankFun M T < matroidRank M := by
  obtain ⟨i,_,hi⟩ := Finset.exists_of_ssubset (ssubset_univ_iff.mpr ne)
  exact (h i hi).trans_le (rankTop M _)

noncomputable def flatValue (M : FinMatroid N) (g : ℕ → Ring20) :=
  ∑ T ∈ flatsFinset M, Polynomial.X ^ matroidRankFun M T *
    g (matroidRank M - matroidRankFun M T)

noncomputable def belowTop (M : FinMatroid N) (g : ℕ → Ring20) (T : Finset (Fin N)) :=
  if isFlat M T ∧ matroidRankFun M T < matroidRank M then
    Polynomial.X ^ matroidRankFun M T * g (matroidRank M - matroidRankFun M T) else 0

lemma flatSplit (M : FinMatroid N) (g : ℕ → Ring20) :
    flatValue M g = Polynomial.X ^ matroidRank M * g 0 + ∑ T, belowTop M g T := by
  have e : isFlat M univ := by intro i hi;exact (hi (mem_univ _)).elim
  unfold flatValue flatsFinset
  rw [sum_filter]
  conv_rhs =>
    lhs
    rw [← sum_ite_eq_of_mem' univ (univ : Finset (Fin N))
      (fun _ => Polynomial.X ^ matroidRank M * g 0) (mem_univ _)]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  by_cases eq : T = univ
  · subst T
    simp [belowTop,matroidRank,e]
  by_cases h : isFlat M T
  · simp [belowTop,h,properFlat M h eq,eq]
  · simp [belowTop,h,eq]

lemma insertFront (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin r) :
    insert (i.castAdd N) (combine U V) = combine (insert i U) V := by
  ext j
  induction j using Fin.addCases with
  | left j => simp [combineLeft]
  | right j =>
    have ne : j.natAdd r ≠ i.castAdd N := by
      intro h
      have e := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at e
      omega
    simp [ne,combineRight]

lemma insertBack (U : Finset (Fin r)) (V : Finset (Fin N)) (i : Fin N) :
    insert (i.natAdd r) (combine U V) = combine U (insert i V) := by
  ext j
  induction j using Fin.addCases with
  | left j =>
    have ne : j.castAdd N ≠ i.natAdd r := by
      intro h
      have e := congrArg Fin.val h
      simp only [Fin.val_natAdd, Fin.val_castAdd] at e
      omega
    simp [ne,combineLeft]
  | right j => simp [combineRight]

lemma properCombine (ha : 0 < a) (U : Finset (Fin (a+b))) (V : Finset (Fin N)) :
    (isFlat (blocks (a+b+N) a b) (combine U V) ∧
      matroidRankFun (blocks (a+b+N) a b) (combine U V) < matroidRank (blocks (a+b+N) a b)) ↔
    isFlat (blocks N a b) V ∧ U.card + matroidRankFun (blocks N a b) V < b+(stripe N a b).card := by
  rw [blockRank ha,allRank,stripeStep,cardCombine,stripeBlock]
  constructor
  · rintro ⟨f,d⟩
    refine ⟨?_,by omega⟩
    intro i hi
    have h := f (i.natAdd (a+b)) (by rwa [combineRight])
    rw [insertBack,blockRank ha,blockRank ha] at h
    omega
  · rintro ⟨f,d⟩
    refine ⟨?_,by omega⟩
    intro i hi
    induction i using Fin.addCases with
    | left i =>
      rw [combineLeft] at hi
      rw [insertFront,blockRank ha,blockRank ha,card_insert_of_notMem hi]
      omega
    | right i =>
      rw [combineRight] at hi
      rw [insertBack,blockRank ha,blockRank ha]
      have := f i hi
      omega

noncomputable def stay (i : ℤ) : Op20 where
  toFun g z := if 0 < (z:ℤ) + i then g ((z:ℤ) + i).toNat else 0
  map_add' g h := by funext z; simp only [Pi.add_apply];split <;> simp
  map_smul' c g := by funext z; simp only [Pi.smul_apply];split <;> simp

noncomputable def rise (i : ℤ) : Op20 := if 0 < i then stay i else 0

lemma stayPair (i j : ℤ) (h : 0 < i ∨ j ≤ 0) : stay i * stay j = stay (i+j) := by
  apply LinearMap.ext
  intro g
  funext z
  rw [mul_apply_eq_comp]
  by_cases hi : 0 < (z:ℤ) + i
  · have e : ((((z:ℤ)+i).toNat:ℕ):ℤ) + j = z + (i+j) := by omega
    simp only [stay,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left hi,e]
  · have e : ¬0 < (z:ℤ) + (i+j) := by omega
    simp only [stay,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_right hi,ite_eq_right e]

lemma stayIdentity (i j : ℤ) :
    rise i * stay j + stay j * stay i = stay j * rise i + stay (i+j) := by
  by_cases h : 0 < i
  · rw [rise,ite_eq_left h,stayPair i j (Or.inl h),add_comm]
  · rw [rise,ite_eq_right h,zero_mul,mul_zero,zero_add,zero_add,
      stayPair j i (Or.inr (le_of_not_gt h)),add_comm]

lemma weightedIdentity (i j : ℤ) (u v : ℕ) :
    ((Polynomial.X : Ring20) ^ u • rise i) * ((Polynomial.X : Ring20) ^ v • stay j) +
      ((Polynomial.X : Ring20) ^ v • stay j) * ((Polynomial.X : Ring20) ^ u • stay i) =
    ((Polynomial.X : Ring20) ^ v • stay j) * ((Polynomial.X : Ring20) ^ u • rise i) +
      (Polynomial.X : Ring20)^(u+v) • stay (i+j) := by
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,← pow_add,show v+u = u+v by omega]
  rw [← smul_add,← smul_add,stayIdentity]

noncomputable def opSum20 (a b n : ℕ) (f : ℤ → Op20) : Op20 :=
  if n = 0 then 1 else ∑ T : Finset (Fin (n*(a+b))),
    (Polynomial.X : Ring20)^T.card • f (delta13 a b n T)

noncomputable def P20 (a b : ℕ) : Op20 :=
  ∑ U : Finset (Fin (a+b)), (Polynomial.X : Ring20)^U.card • stay (d13 b U)

noncomputable def U20 (a b n : ℕ) := opSum20 a b n rise
noncomputable def W20 (a b n : ℕ) := opSum20 a b n stay

lemma opStep20 (a b n : ℕ) :
    W20 a b (n+1) = ∑ U : Finset (Fin (a+b)), ∑ V : Finset (Fin (n*(a+b))),
      (Polynomial.X : Ring20)^(V.card+U.card) • stay (delta13 a b n V + d13 b U) := by
  rw [W20,opSum20,ite_eq_right (Nat.succ_ne_zero _)]
  unfold delta13 d13
  rw [Nat.succ_mul n (a+b),add_comm (n*(a+b)),
    ← Equiv.sum_comp (splitEquiv (a+b) (n*(a+b))),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  change (Polynomial.X : Ring20)^(combine U V).card •
    stay ((↑((n+1)*b):ℤ) - (combine U V).card) = _
  rw [cardCombine,Nat.succ_mul,Nat.cast_add,Nat.cast_add,add_comm U.card V.card]
  congr 2
  omega

lemma opCommute20 (a b n : ℕ) :
    U20 a b n * P20 a b + P20 a b * W20 a b n =
    P20 a b * U20 a b n + W20 a b (n+1) := by
  by_cases hn : n = 0
  · subst n
    have h : W20 a b 1 = P20 a b := by
      rw [W20,opSum20,ite_eq_right (one_ne_zero : (1:ℕ) ≠ 0)]
      unfold delta13
      rw [one_mul (a+b),one_mul b]
      rfl
    rw [show 0+1 = 1 by rfl,h]
    simp [U20,W20,opSum20]
  rw [U20,W20,opSum20,opSum20,ite_eq_right hn,ite_eq_right hn,
    opStep20,P20,mul_sum,sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro U _
  rw [sum_mul,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact Finset.sum_congr rfl (fun V _ => weightedIdentity _ _ _ _)

lemma atOrigin (a b n : ℕ) (g : ℕ → Ring20) : W20 a b n g 0 = U20 a b n g 0 := by
  unfold W20 U20 opSum20
  split
  · rfl
  simp only [LinearMap.sum_apply,Finset.sum_apply,LinearMap.smul_apply,Pi.smul_apply]
  apply sum_congr rfl
  intro T _
  unfold rise
  split
  · rfl
  · rename_i h
    simp [stay,h]

lemma belowValue (ha : 0 < a) (U : Finset (Fin (a+b))) (V : Finset (Fin N))
    (g : ℕ → Ring20) :
    belowTop (blocks (a+b+N) a b) g (combine U V) =
    if isFlat (blocks N a b) V then
      Polynomial.X ^ matroidRankFun (blocks N a b) V *
        (((Polynomial.X : Ring20)^U.card • stay (d13 b U)) g
          (matroidRank (blocks N a b) - matroidRankFun (blocks N a b) V)) else 0 := by
  have h := rankTop (blocks N a b) V
  rw [allRank] at h
  simp only [belowTop,properCombine ha]
  rw [allRank,allRank,stripeStep,cardCombine,stripeBlock,blockRank ha]
  let c := (stripe N a b).card
  let r := matroidRankFun (blocks N a b) V
  change (if isFlat _ V ∧ U.card+r < b+c then
      Polynomial.X ^ min (U.card+r) (b+c) * g (b+c-min (U.card+r) (b+c)) else 0) =
    if isFlat _ V then Polynomial.X ^ r *
      (Polynomial.X ^ U.card *
        (if 0 < (↑(c-r):ℤ) + d13 b U then g ((↑(c-r):ℤ) + d13 b U).toNat else 0)) else 0
  change r ≤ c at h
  by_cases f : isFlat (blocks N a b) V
  · simp only [f,true_and,ite_true]
    by_cases l : U.card+r < b+c
    · have e : 0 < (↑(c-r):ℤ) + d13 b U := by unfold d13;omega
      rw [ite_eq_left l,ite_eq_left e,min_eq_left l.le]
      rw [show ((↑(c-r):ℤ)+d13 b U).toNat = b+c-(U.card+r) by unfold d13;omega,pow_add]
      ring
    · have e : ¬0 < (↑(c-r):ℤ) + d13 b U := by unfold d13;omega
      rw [ite_eq_right l,ite_eq_right e,mul_zero,mul_zero]
  · simp [f]

lemma combinedValue (ha : 0 < a) (N b : ℕ) (g : ℕ → Ring20) :
    flatValue (blocks (a+b+N) a b) g =
      Polynomial.X ^ (b+(stripe N a b).card) * g 0 + flatValue (blocks N a b) (P20 a b g) := by
  rw [flatSplit,allRank,stripeStep,cardCombine,stripeBlock]
  congr 1
  rw [← Equiv.sum_comp (splitEquiv (a+b) N),Fintype.sum_prod_type,sum_comm]
  unfold flatValue flatsFinset
  rw [sum_filter]
  apply sum_congr rfl
  intro V _
  change (∑ U, belowTop _ _ (combine U V)) = _
  simp_rw [belowValue ha]
  by_cases h : isFlat (blocks N a b) V
  · simp only [h,ite_true,P20,LinearMap.sum_apply,Finset.sum_apply,mul_sum]
  · simp [h]

noncomputable def flatN (a b n : ℕ) (g : ℕ → Ring20) :=
  flatValue (blocks (n*(a+b)) a b) g

lemma flatStart (a b : ℕ) (g : ℕ → Ring20) : flatN a b 0 g = g 0 := by
  rw [flatN,flatSplit,allRank,stripeSize]
  have z (T : Finset (Fin (0*(a+b)))) :
      belowTop (blocks (0*(a+b)) a b) g T = 0 := by
    rw [belowTop,allRank,stripeSize]
    simp
  simp only [z,sum_const_zero,Nat.zero_mul,pow_zero,one_mul,add_zero]

lemma flatNext (ha : 0 < a) (b n : ℕ) (g : ℕ → Ring20) :
    flatN a b (n+1) g =
      (Polynomial.X ^ b)^(n+1) * g 0 + flatN a b n (P20 a b g) := by
  rw [flatN,Nat.succ_mul,add_comm (n*(a+b)),combinedValue ha,stripeSize,← pow_mul,
    Nat.mul_succ,add_comm b (n*b),Nat.mul_comm n b]
  rfl

lemma flatFactor (ha : 0 < a) (b n : ℕ) (g : ℕ → Ring20) :
    flatN a b (n+1) g =
      (P20 a b ^ (n+1)) g 0 + Polynomial.X ^ b * flatN a b n g := by
  induction n generalizing g with
  | zero =>
    rw [flatNext ha,flatStart,flatStart,pow_one,pow_one,add_comm]
  | succ n ih =>
    rw [flatNext ha,ih,flatNext ha,pow_succ (P20 a b) (n+1),mul_apply_eq_comp,
      pow_succ (Polynomial.X ^ b) (n+1)]
    ring

noncomputable def whU (a b n : ℕ) := whitneyPoly (uniformMatroid (n*b) (n*(a+b)))
noncomputable def whC (a b n : ℕ) := whitneyPoly (catalanMatroid n a b)

lemma uniformFlatTop {k N : ℕ} (hk : k ≤ N) (A : Finset (Fin N)) :
    (isFlat (uniformMatroid k N) A ∧ matroidRankFun (uniformMatroid k N) A <
      matroidRank (uniformMatroid k N)) ↔ A.card < k := by
  rw [uniformRank,matroidRank,uniformRank,card_univ,Fintype.card_fin,min_eq_right hk]
  refine ⟨fun h => by omega,fun h => ⟨?_,by omega⟩⟩
  intro i hi
  rw [uniformRank,uniformRank,card_insert_of_notMem hi]
  omega

lemma uniformWhitney (a b n : ℕ) :
    whU a b n = (Polynomial.X ^ b)^n +
      ∑ T : Finset (Fin (n*(a+b))),
        if T.card < n*b then Polynomial.X ^ T.card else 0 := by
  let M := uniformMatroid (n*b) (n*(a+b))
  have h : flatValue M 1 = whU a b n := by
    simp [flatValue,whU,whitneyPoly,M]
  have hk : n*b ≤ n*(a+b) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  have rank : matroidRank M = n*b := by
    rw [matroidRank,uniformRank,card_univ,Fintype.card_fin,min_eq_right hk]
  rw [← h,flatSplit,rank,Pi.one_apply,mul_one,← pow_mul,Nat.mul_comm b n]
  congr 1
  apply sum_congr rfl
  intro T _
  simp only [M,belowTop,uniformFlatTop hk,Pi.one_apply,mul_one]
  rw [uniformRank]
  split
  · rename_i ht
    rw [min_eq_left ht.le]
  · rfl

noncomputable def properU (a b n : ℕ) : Ring20 :=
  if n = 0 then 1 else whU a b n - (Polynomial.X ^ b)^n

noncomputable def positivePaths (a b n : ℕ) : Ring20 := (P20 a b ^ n) 1 0

lemma riseFactor (a b n : ℕ) : U20 a b n 1 = properU a b n • (1 : ℕ → Ring20) := by
  by_cases hn : n = 0
  · simp [U20,opSum20,properU,hn]
  funext z
  simp only [properU,U20,opSum20,ite_eq_right hn,uniformWhitney,add_sub_cancel_left,
    LinearMap.sum_apply,Finset.sum_apply,Pi.smul_apply,LinearMap.smul_apply,Pi.one_apply,
    smul_eq_mul,mul_one]
  apply sum_congr rfl
  intro T _
  by_cases h : T.card < n*b
  · have pos : 0 < delta13 a b n T := by unfold delta13;omega
    have zpos : 0 < (z:ℤ)+delta13 a b n T := by omega
    simp [rise,stay,h,pos,zpos]
  · have neg : ¬0 < delta13 a b n T := by unfold delta13;omega
    simp [rise,h,neg]

lemma pathRecurrence (a b n : ℕ) :
    (n:Ring20) * positivePaths a b n =
    ∑ i ∈ Icc 1 n, properU a b i * positivePaths a b (n-i) := by
  have e := (rowAt 0 (P20 a b) (U20 a b) (W20 a b) (by simp [U20,opSum20])
    (by simp [W20,opSum20]) (opCommute20 a b) (atOrigin a b) n 1).symm
  rw [succ_nsmul,nsmul_eq_mul,rowSum] at e
  simp only [LinearMap.sum_apply,Finset.sum_apply,mul_apply_eq_comp,riseFactor,
    map_smul,Pi.smul_apply,smul_eq_mul] at e
  have part : range (n+1) = insert 0 (Icc 1 n) := by
    ext i
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [part,sum_insert (by simp),show properU a b 0 = 1 by simp [properU],one_mul,Nat.sub_zero] at e
  exact add_left_cancel ((add_comm _ _).trans e)

lemma fullRecurrence {R : Type} [CommRing R] (U V Y W : ℕ → R) (H : R)
    (h0 : Y 0 = W 0)
    (hU : ∀ i, 0 < i → V i = U i + H^i)
    (hW : ∀ n, W (n+1) = Y (n+1) + H*W n)
    (hY : ∀ n : ℕ, (n:R) * Y n = ∑ i ∈ Icc 1 n, U i * Y (n-i)) (n : ℕ) :
    (n:R) * W n = ∑ i ∈ Icc 1 n, V i * W (n-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have geom : (∑ i ∈ Icc 1 n, H^(i+1)*W (n-i)) + H*W n =
        ∑ i ∈ Icc 1 (n+1), H^i*W (n+1-i) := by
      have e : insert 0 (Icc 1 n) = Icc 0 n := by
        ext i; simp only [mem_insert,mem_Icc];omega
      calc
        _ = ∑ i ∈ insert 0 (Icc 1 n), H^(i+1)*W (n-i) := by
          rw [sum_insert (by simp),Nat.sub_zero,zero_add,pow_one,add_comm]
        _ = _ := by
          rw [e]
          apply sum_bij (fun i _ => i+1)
          · intro i hi
            simp only [mem_Icc] at hi ⊢
            omega
          · intro i _ j _ eq
            omega
          · intro j hj
            rw [mem_Icc] at hj
            exact ⟨j-1,mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩,by omega⟩
          · intro i _
            rw [Nat.succ_sub_succ_eq_sub]
    have comp :
        (∑ i ∈ Icc 1 (n+1), U i * Y (n+1-i)) + H * ∑ i ∈ Icc 1 n, V i * W (n-i) =
        (∑ i ∈ Icc 1 (n+1), U i * W (n+1-i)) + ∑ i ∈ Icc 1 n, H^(i+1)*W (n-i) := by
      rw [sum_Icc_succ_top (by omega : 1 ≤ n+1),
        sum_Icc_succ_top (f := fun i => U i * W (n+1-i)) (by omega : 1 ≤ n+1),
        Nat.sub_self,h0,mul_sum,add_right_comm,add_right_comm (∑ i ∈ Icc 1 n, U i * W (n+1-i))]
      congr 1
      rw [← sum_add_distrib,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      obtain ⟨hi,le⟩ := mem_Icc.mp hi
      rw [hU i hi,show n+1-i = n-i+1 by omega,hW,pow_succ]
      ring
    calc
      _ = ((↑(n+1) : R)*Y (n+1) + H*((n:R)*W n)) + H*W n := by
        rw [hW]
        push_cast
        ring
      _ = _ := by
        rw [hY,ih,comp,add_assoc,geom,← sum_add_distrib]
        exact sum_congr rfl fun i hi => by rw [hU i (mem_Icc.mp hi).1,add_mul]

lemma whCeq (a b n : ℕ) : whC a b n = flatN a b n 1 := by
  unfold whC whitneyPoly flatN flatValue
  simp only [Pi.one_apply,mul_one]
  rfl

lemma whRec (ha : 0 < a) (b n : ℕ) :
    (n:Ring20)*whC a b n = ∑ i ∈ Icc 1 n, whU a b i * whC a b (n-i) := by
  apply fullRecurrence (properU a b) _ (positivePaths a b) _ (Polynomial.X ^ b)
    _ _ _ (pathRecurrence a b) n
  · simp [whCeq,flatStart,positivePaths]
  · intro i hi
    rw [properU,ite_eq_right hi.ne',sub_add_cancel]
  · intro k
    rw [whCeq,whCeq,flatFactor ha]
    rfl

lemma identifyWhitney (ha : 0 < a) (b n : ℕ) :
    whC a b n = partitionSum Polynomial.C (whU a b) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      rw [whCeq,flatStart]
      simp [partitionSum,partitionTerm,zLambda]
    have hn : (n:Ring20) ≠ 0 := by exact_mod_cast h
    apply mul_left_cancel₀ hn
    rw [whRec ha,partRecurrence]
    apply sum_congr rfl
    intro i hi
    rw [ih (n-i) (by have := mem_Icc.mp hi;omega)]

theorem prove_claim_20 : Audit.A1640.claim_20 := by
  intro n a b _ ha _
  exact identifyWhitney ha b n

end Sub.S8408
