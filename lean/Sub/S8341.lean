import Mathlib
import Audit.A1640

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8341

open Audit.A1640 Finset
open scoped Classical

variable {n : ℕ} {S I T : Finset (Fin n)} {x y : Fin n}

-- Capacity at row t is the number of boxes at t or later.
def rows (S : Finset (Fin n)) (t : Fin n) := S.filter (fun a => t ≤ a)
def fits (S I : Finset (Fin n)) := ∀ t, (rows I t).card ≤ (rows S t).card

theorem rowsErase {t : Fin n} (hx : x∈I) (le : t≤x) :
    (rows (I.erase x) t).card+1=(rows I t).card := by
  unfold rows
  rw [filter_erase,card_erase_add_one (mem_filter.mpr ⟨hx,le⟩)]

theorem shrinkFit {t : Fin n} (ok : fits S I) (hx : x∈I) (le : t≤x) (y : Fin n) :
    (rows (I.erase x) t).card ≤ (rows (S.erase y) t).card := by
  have a := rowsErase hx le
  have b := ok t
  have c : (rows S t).card ≤ (rows (S.erase y) t).card+1 := by
    unfold rows
    rw [filter_erase]
    by_cases mem : y∈S.filter (fun a => t ≤ a)
    · rw [card_erase_add_one mem]
    · rw [erase_eq_of_notMem mem];omega
  omega

theorem addFit (ok : fits (S.erase y) I) (fresh : x∉I) (hy : y∈S) (le : x≤y) :
    fits S (insert x I) := by
  intro t
  have old := ok t
  by_cases use : t≤x
  · have a := rowsErase (mem_insert_self x I) use
    rw [erase_insert fresh] at a
    have b := rowsErase hy (use.trans le)
    omega
  · have eq : rows (insert x I) t=rows I t := by unfold rows;rw [filter_insert,ite_eq_right use]
    rw [eq]
    exact old.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))

-- When x is accepted in the first eligible box y, every threshold
-- between x and y sees exactly the same supply as x.
theorem removeAccepted (ok : fits S I) (hx : x∈I) (first : ∀ a∈rows S x, y ≤ a) :
    fits (S.erase y) (I.erase x) := by
  intro t
  rcases le_total t x with le|le
  · exact shrinkFit ok hx le y
  rcases le_or_gt t y with inside|after
  · have sub : rows (I.erase x) t ⊆ rows (I.erase x) x := by
      intro a ha
      exact mem_filter.mpr ⟨(mem_filter.mp ha).1,le.trans (mem_filter.mp ha).2⟩
    have sub' : rows (S.erase y) x ⊆ rows (S.erase y) t := by
      intro a ha
      obtain ⟨m,high⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨m,inside.trans (first a (mem_filter.mpr ⟨(mem_erase.mp m).2,high⟩))⟩
    exact (card_le_card sub).trans ((shrinkFit ok hx le_rfl y).trans (card_le_card sub'))
  · have eq : rows (S.erase y) t=rows S t := by
      unfold rows
      rw [filter_erase,erase_eq_of_notMem (fun h => after.not_ge (mem_filter.mp h).2)]
    rw [eq]
    exact (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans (ok t)

-- If x is absent from a competitor, removing its greatest element
-- costs just one. Every nonempty row count then drops by one.
theorem removeLargest (ok : fits S I) (ne : I.Nonempty) (y : Fin n) :
    fits (S.erase y) (I.erase (I.max' ne)) := by
  intro t
  by_cases le : t ≤ I.max' ne
  · exact shrinkFit ok (max'_mem _ _) le y
  · have emp : rows (I.erase (I.max' ne)) t=∅ := by
      exact filter_eq_empty_iff.mpr (fun a ha ht => le (ht.trans (le_max' I a (mem_erase.mp ha).2)))
    rw [emp,card_empty]
    exact Nat.zero_le _

theorem optimal (w : List (Fin n)) (S : Finset (Fin n)) (nd : w.Nodup) :
    (∃ I ⊆ w.toFinset, fits S I ∧ I.card=fillingAux w S) ∧
    (∀ I ⊆ w.toFinset, fits S I → I.card ≤ fillingAux w S) := by
  induction w generalizing S with
  | nil =>
    exact ⟨⟨∅,empty_subset _,fun _ => by simp [rows],rfl⟩,
      fun I sub _ => by have : I=∅ := by simpa using sub
                        rw [this,card_empty];exact Nat.zero_le _⟩
  | cons x w ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp nd
    have fresh : x∉w.toFinset := by simpa using notin
    rw [fillingAux,List.toFinset_cons]
    change (∃ I ⊆ insert x w.toFinset, fits S I ∧ I.card=
      if h : (rows S x).Nonempty then 1+fillingAux w (S.erase ((rows S x).min' h)) else fillingAux w S) ∧
      (∀ I ⊆ insert x w.toFinset, fits S I → I.card ≤
      if h : (rows S x).Nonempty then 1+fillingAux w (S.erase ((rows S x).min' h)) else fillingAux w S)
    by_cases available : (rows S x).Nonempty
    · simp only [dite_eq_left available]
      let y := (rows S x).min' available
      have hy : y∈rows S x := min'_mem _ _
      obtain ⟨box,le⟩ := mem_filter.mp hy
      obtain ⟨⟨J,sub,ok,size⟩,high⟩ := ih (S.erase y) nd
      have absent : x∉J := fun hx => fresh (sub hx)
      refine ⟨⟨insert x J,insert_subset_insert x sub,addFit ok absent box le,?_⟩,?_⟩
      · rw [card_insert_of_notMem absent,size,add_comm]
      intro I incl fit
      change I.card ≤ 1+fillingAux w (S.erase y)
      by_cases use : x∈I
      · have sub' : I.erase x ⊆ w.toFinset := by
          intro a ha
          exact (mem_insert.mp (incl (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
        have h := high _ sub' (removeAccepted fit use (fun _ m => min'_le _ _ m))
        rw [←card_erase_add_one use]
        omega
      · have sub' := (subset_insert_iff_of_notMem use).mp incl
        rcases I.eq_empty_or_nonempty with eq|ne
        · simp [eq]
        have h := high _ ((erase_subset _ _).trans sub') (removeLargest fit ne y)
        have d := card_erase_add_one (max'_mem I ne)
        omega
    · simp only [dite_eq_right available]
      obtain ⟨⟨J,sub,ok,size⟩,high⟩ := ih S nd
      refine ⟨⟨J,sub.trans (subset_insert _ _),ok,size⟩,?_⟩
      intro I sub fit
      have no : x∉I := by
        intro hx
        have ne : (rows I x).Nonempty := ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
        exact available (card_pos.mp ((card_pos.mpr ne).trans_le (fit x)))
      exact high I ((subset_insert_iff_of_notMem no).mp sub) fit

theorem extendBasis (M : FinMatroid n) (ind : M.indep I) : ∃ B∈basesFinset M, I ⊆ B := by
  let F := univ.filter (fun B => M.indep B ∧ I ⊆ B)
  have mem : I∈F := mem_filter.mpr ⟨mem_univ _,ind,Subset.rfl⟩
  obtain ⟨B,m,largest⟩ := exists_max_image F card ⟨I,mem⟩
  obtain ⟨_,ok,sub⟩ := mem_filter.mp m
  refine ⟨B,mem_filter.mpr ⟨mem_univ _,ok,?_⟩,sub⟩
  intro J good sup
  exact (eq_of_subset_of_card_le sup (largest J
    (mem_filter.mpr ⟨mem_univ _,good,sub.trans sup⟩))).symm

theorem prove_claim_3 : Audit.A1640.claim_3 := by
  intro n S T w nd eq
  subst T
  obtain ⟨⟨I,sub,fit,size⟩,high⟩ := optimal w S nd
  let M := schubertMatroid n S
  change matroidRankFun M w.toFinset = fillingAux w S
  apply le_antisymm
  · apply Finset.sup_le
    intro B mem
    have ind : M.indep B := (mem_filter.mp mem).2.1
    exact high _ inter_subset_left (M.subset_indep inter_subset_right ind)
  · obtain ⟨B,mem,incl⟩ := extendBasis (I:=I) M fit
    rw [←size]
    exact (card_le_card (subset_inter sub incl)).trans
      (Finset.le_sup (f:=fun B => (w.toFinset ∩ B).card) mem)

-- Lemma 3.2 states equality of labeled indicator functions. The two
-- singleton cuts below have the same circular gaps but different values
-- at the point (1,1,0,0). They do agree up to permuting coordinates.
def front : Finset (Fin 4) := {0,1}
def point : Fin 4 → ℝ := basisVec front

theorem frontBasis : isBasis (catalanMatroidStd 2) front := by
  have good : ∀ t : Fin 4, (front.filter (fun y => t≤y)).card ≤
      ((univ.filter (fun i : Fin 4 => i.val%2=1)).filter (fun y => t≤y)).card := by decide
  refine ⟨good,?_⟩
  intro I ok sub
  have lim := ok 0
  change (I.filter (fun i => (0:Fin 4) ≤ i)).card ≤
    ((univ.filter (fun i : Fin 4 => i.val%2=1)).filter (fun y => (0:Fin 4)≤y)).card at lim
  have eq : I.filter (fun i => (0:Fin 4) ≤ i)=I :=
    filter_eq_self.mpr fun i _ => Fin.zero_le i
  rw [eq] at lim
  exact (eq_of_subset_of_card_le sub (lim.trans (by decide))).symm

theorem tailBound : matroidPolytope (catalanMatroidStd 2) ⊆
    {z : Fin 4 → ℝ | z 2+z 3 ≤ 1} := by
  apply convexHull_min
  · rintro _ ⟨B,ok,rfl⟩
    have lim := ok.1 2
    change (B.filter (fun i => (2:Fin 4) ≤ i)).card ≤
      ((univ.filter (fun i : Fin 4 => i.val%2=1)).filter (fun y => (2:Fin 4)≤y)).card at lim
    have bad (a : (2:Fin 4)∈B) (b : (3:Fin 4)∈B) : False := by
      have sub : ({2,3}:Finset (Fin 4)) ⊆ B.filter (fun i => 2 ≤ i) :=
        insert_subset (mem_filter.mpr ⟨a,le_rfl⟩) (singleton_subset_iff.mpr
          (mem_filter.mpr ⟨b,by decide⟩))
      exact (show ¬({2,3}:Finset (Fin 4)).card ≤
        ((univ.filter (fun i : Fin 4 => i.val%2=1)).filter (fun y => 2≤y)).card by decide)
          ((card_le_card sub).trans lim)
    change basisVec B 2+basisVec B 3 ≤ 1
    unfold basisVec
    split_ifs <;> first | norm_num;done | exact (bad (by assumption) (by assumption)).elim
  · intro u hu v hv a b pa pb ab
    change u 2+u 3 ≤ 1 at hu
    change v 2+v 3 ≤ 1 at hv
    change a*u 2+b*v 2+(a*u 3+b*v 3) ≤ 1
    linarith [mul_le_mul_of_nonneg_left hu pa,mul_le_mul_of_nonneg_left hv pb]

theorem pointIn : point ∈ QSet 2 {0} := by
  rw [QSet,Set.mem_iInter₂]
  intro i hi
  rw [mem_singleton] at hi
  subst i
  have fixed : (fun i : Fin (2*2) => point ⟨(i.1 + 2 * (0:Fin 2).1) % (2*2),
      Nat.mod_lt _ (by norm_num)⟩) = point := by
    funext i
    exact congrArg point (Fin.ext (by simp [Nat.mod_eq_of_lt i.2]))
  unfold shiftedCatalanPolytope
  change (fun i : Fin (2*2) => point ⟨(i.1 + 2 * (0:Fin 2).1) % (2*2),
    Nat.mod_lt _ (by norm_num)⟩) ∈ matroidPolytope (catalanMatroidStd 2)
  rw [fixed]
  exact subset_convexHull ℝ _ ⟨front,frontBasis,rfl⟩

theorem pointOut : point ∉ QSet 2 {1} := by
  intro h
  have v := Set.mem_iInter₂.mp h (1:Fin 2) (mem_singleton_self _)
  have eq := tailBound v
  change point 0+point 1 ≤ 1 at eq
  norm_num [point,basisVec,front] at eq

theorem refute_claim_6 : ¬Audit.A1640.claim_6 := by
  intro h
  let lam := Nat.Partition.indiscrete 2
  have gap (i : Fin 2) : circularGaps 2 {i}=lam.parts := by
    rw [Nat.Partition.indiscrete_parts (by norm_num : 2≠0)]
    simp [circularGaps,listGapsAux]
  have eq := (h 2 (by decide) lam {0} (singleton_nonempty 0) (gap 0)).trans
    (h 2 (by decide) lam {1} (singleton_nonempty 1) (gap 1)).symm
  have bad := congrFun eq point
  unfold setIndicator at bad
  rw [ite_eq_left pointIn,ite_eq_right pointOut] at bad
  exact one_ne_zero bad

end Sub.S8341
