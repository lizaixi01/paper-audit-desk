import Mathlib
import Audit.A3636
import Audit.A3636s33

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3636s33

open Audit.A3636 Audit.A3636s33 Finset Matrix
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


private theorem unit18 {x : ℝ} (h : sgEntry x) : x*x = |x| := by
  rcases h with h|(h|h) <;> norm_num [h]

variable [DecidableEq V] [DecidableEq E]

private theorem gram18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    H * Hᵀ = sgL A := by
  classical
  ext i j
  rw [Matrix.mul_apply,sgL,Matrix.sub_apply,sgD,diagonal_apply]
  simp only [transpose_apply]
  by_cases e : i = j
  · subst j
    simp only [unit18 (h.2.1 i _),h.1.1,deg_formula h,sub_zero,if_true]
  · rw [if_neg e,zero_sub]
    let t := (h.2.2.2 i j e)
    have he (k : E) : H i k * H j k = |H i k| * |H j k| * (-A i j) := by
      by_cases a : H i k = 0
      · simp [a]
      by_cases b : H j k = 0
      · simp [b]
      rw [t.2 k a b,val_abs (h.2.1 i k),val_abs (h.2.1 j k),if_pos a,if_pos b,one_mul,one_mul]
    simp only [he,← Finset.sum_mul,t.1]
    rcases h.1.2.2 i j with u|(u|u) <;> norm_num [u]

private theorem col18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) (e : E) :
    (Hᵀ * H) e e = 2 := by
  simp only [Matrix.mul_apply,transpose_apply,unit18 (h.2.1 _ _),h.2.2.1 e]

private theorem line18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    sgLine H = (2:ℝ) • (1 : Matrix E E ℝ) - Hᵀ * H := by
  ext e f
  by_cases he : e = f
  · subst f
    simp [sgLine,col18 h]
  · simp [sgLine,he,Matrix.mul_apply,one_apply]

private theorem trace18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    trace (sgL A) = (Fintype.card E : ℝ) * 2 := by
  rw [← gram18 h,trace_mul_comm]
  simp [Matrix.trace,Matrix.diag_apply,col18 h]

private theorem roots18 (M : SgM V) (h : M.IsHermitian) :
    sgSpec ((2:ℝ) • (1 : SgM V) - M) = (sgSpec M).map (fun x => 2-x) := by
  let U : SgM V := h.eigenvectorUnitary
  have u : U * star U = 1 := h.eigenvectorUnitary.property.2
  have v : star U * U = 1 := h.eigenvectorUnitary.property.1
  let D := diagonal (RCLike.ofReal ∘ h.eigenvalues : V → ℝ)
  have hm : M = U * D * star U := h.spectral_theorem
  have hs : (2:ℝ) • (1 : SgM V) - M = U * ((2:ℝ) • (1 : SgM V) - D) * star U := by
    rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,u,← hm]
  rw [sgSpec,sgSpec,hs,charpoly_mul_comm _ (star U),← Matrix.mul_assoc,v,Matrix.one_mul,
    h.roots_charpoly_eq_eigenvalues,Multiset.map_map,Matrix.smul_one_eq_diagonal]
  unfold D
  rw [diagonal_sub,charpoly_diagonal,Polynomial.roots_prod]
  · simp [Function.comp_def,-map_sub]
  · simp [-map_sub,prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

private theorem card18 (M : SgM V) (h : M.IsHermitian) :
    (sgSpec M).card = Fintype.card V := by
  simp [sgSpec,h.roots_charpoly_eq_eigenvalues]

private theorem lap18 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    (sgL A).IsHermitian := by
  rw [← gram18 h]
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using isHermitian_mul_conjTranspose_self H

private theorem tgram18 (H : Matrix V E ℝ) : (Hᵀ * H).IsHermitian := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self H

private theorem compare18 {W F : Type} [Fintype W] [DecidableEq W] [Fintype F]
    [DecidableEq F] {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H)
    {B : SgM W} {K : Matrix W F ℝ} (k : sgInc B K) (e : V ≃ W)
    (eq : sgL B = Matrix.reindex e e (sgL A)) :
    Fintype.card E = Fintype.card F ∧ sgSpec (sgLine H) = sgSpec (sgLine K) := by
  have tr : trace (sgL A) = trace (sgL B) := by
    rw [eq,Matrix.trace,Matrix.trace,← e.sum_comp]
    simp
  rw [trace18 h,trace18 k] at tr
  have cnt : Fintype.card E = Fintype.card F := by
    exact_mod_cast (mul_right_cancel₀ (by norm_num : (2:ℝ) ≠ 0) tr)
  have ha := charpoly_mul_comm' H Hᵀ
  have hb := charpoly_mul_comm' K Kᵀ
  rw [gram18 h,cnt,Fintype.card_congr e] at ha
  rw [gram18 k,eq,Matrix.charpoly_reindex] at hb
  have hc : (Hᵀ * H).charpoly = (Kᵀ * K).charpoly :=
    mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) (ha.symm.trans hb)
  refine ⟨cnt,?_⟩
  rw [line18 h,line18 k,roots18 _ (tgram18 H),roots18 _ (tgram18 K),sgSpec,sgSpec,hc]

private def comp18 (A : SgM V) (x : V) : Set V :=
  {y | Relation.ReflTransGen (fun i j => A i j ≠ 0) x y}

private theorem refl18 {A : SgM V} {x : V} : x ∈ comp18 A x :=
  Relation.ReflTransGen.refl

private theorem ceq18 {A : SgM V} (g : sgGraph A) {x y : V} (hy : y ∈ comp18 A x) :
    comp18 A y = comp18 A x := by
  let R := fun i j => A i j ≠ 0
  change Relation.ReflTransGen R x y at hy
  have rev : Relation.ReflTransGen R y x := by
    induction hy with
    | refl => exact .refl
    | @tail b c _ e ih =>
      exact Relation.ReflTransGen.head (show A c b ≠ 0 by rw [g.2.1]; exact e) ih
  exact Set.Subset.antisymm (fun _ h => hy.trans h) (fun _ h => rev.trans h)


variable {n : ℕ}
private theorem reach33 (G : FinGraph n) (i j : Fin n) :
    G.reachable i j = true ↔ Relation.ReflTransGen (fun x y => G.adj x y = true) i j := by
  let B : SimpleGraph (Fin n) := ⟨fun x y => G.adj x y = true,
    ⟨fun _ _ h => (G.symm _ _).trans h⟩,⟨fun i h => by
      change G.adj i i = true at h
      rw [G.loopless] at h
      contradiction⟩⟩
  have step (k : ℕ) (x y : Fin n) :
      G.reachWithin (k+1) x y = true ↔ x = y ∨ (∃ z, B.Adj x z ∧ G.reachWithin k z y = true) := by
    simp [FinGraph.reachWithin,B]
  constructor
  · suffices ∀ k x y, G.reachWithin k x y = true → Relation.ReflTransGen B.Adj x y from
      this _ i j
    intro k
    induction k with
    | zero =>
      intro x y h
      have xy : x = y := by simpa [FinGraph.reachWithin] using h
      subst y
      exact .refl
    | succ k ih =>
      intro x y h
      rcases (step k x y).mp h with rfl|⟨z,q,r⟩
      · exact .refl
      · exact Relation.ReflTransGen.head q (ih _ _ r)
  · intro hj
    obtain ⟨p,hp⟩ := ((B.reachable_iff_reflTransGen i j).mpr hj).exists_isPath
    have run (k : ℕ) (x y : Fin n) (q : B.Walk x y) : q.length ≤ k → G.reachWithin k x y = true := by
      induction k generalizing x y with
      | zero =>
        cases q with
        | nil => simp [FinGraph.reachWithin]
        | cons => simp
      | succ k ih =>
        intro h
        rw [step]
        cases q with
        | nil => exact Or.inl rfl
        | cons a p =>
          exact Or.inr ⟨_,a,ih _ _ p (by simpa using h)⟩
    apply run n i j p
    simpa using hp.length_lt.le

private theorem rr33 (G : FinGraph n) (e : Fin n ≃ V) (A : SgM V)
    (ad : ∀ i j, G.adj i j = true ↔ A (e i) (e j) ≠ 0) (i j : Fin n) :
    G.reachable i j = true ↔ e j ∈ comp18 A (e i) := by
  rw [reach33]
  let R := fun x y => A x y ≠ 0
  let J := fun i j => G.adj i j = true
  constructor
  · intro h
    exact Relation.ReflTransGen.lift (p := R) (r := J) e (fun i j => (ad i j).mp) i j h
  · intro h
    have t := Relation.ReflTransGen.lift (p := J) (r := R) e.symm
      (fun a b h => (ad _ _).mpr (by simpa [R] using h)) _ _ h
    change Relation.ReflTransGen J (e.symm (e i)) (e.symm (e j)) at t
    rwa [e.symm_apply_apply,e.symm_apply_apply] at t


private theorem count33 (G : FinGraph n) (e : Fin n ≃ V) (A : SgM V) (g : sgGraph A)
    (ad : ∀ i j, G.adj i j = true ↔ A (e i) (e j) ≠ 0) :
    sgC A = G.componentCount := by
  classical
  let K : Set (Set V) := {s | sgComp A s}
  let U := univ.filter fun i => ∀ u : Fin n, G.reachable u i = true → i.val ≤ u.val
  let f := fun i => comp18 A (e i)
  have reach (i j : Fin n) : G.reachable j i = true ↔ e j ∈ f i := by
    rw [rr33 G e A ad]
    constructor
    · intro h
      unfold f
      rw [ceq18 g h]
      exact refl18
    · intro h
      rw [ceq18 g h]
      exact refl18
  have bij : Set.BijOn f (U : Set (Fin n)) K := by
    constructor
    · intro i _
      exact ⟨e i,rfl⟩
    constructor
    · intro i hi j hj h
      exact le_antisymm
        ((mem_filter.mp hi).2 j ((reach _ _).mpr (by rw [h];exact refl18)))
        ((mem_filter.mp hj).2 i ((reach _ _).mpr (by rw [← h];exact refl18)))
    · rintro C ⟨x,rfl⟩
      let T := univ.filter fun i => e i ∈ comp18 A x
      have hn : T.Nonempty := ⟨e.symm x,mem_filter.mpr ⟨mem_univ _,by
        simp only [Equiv.apply_symm_apply];exact refl18⟩⟩
      let i := T.min' hn
      have hi : e i ∈ comp18 A x := (mem_filter.mp (T.min'_mem hn)).2
      have he : f i = comp18 A x := ceq18 g hi
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,he⟩
      intro j hj
      have q : e j ∈ f i := (reach _ _).mp hj
      rw [he] at q
      exact T.min'_le _ (mem_filter.mpr ⟨mem_univ _,q⟩)
  have h := Nat.card_congr (bij.equiv f)
  change Nat.card (↥U) = sgC A at h
  rw [← h,Nat.card_eq_fintype_card,Fintype.card_coe]
  simp [FinGraph.componentCount,U]

private theorem adj33 (G : FinGraph n) (i j : Fin n) :
    G.adj i j = true ↔ G.adjMatrix i j ≠ 0 := by
  cases a : G.adj i j <;> simp [FinGraph.adjMatrix,a]

private theorem pos33 (G : FinGraph n) : sgPositive G.adjMatrix := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    simp [FinGraph.adjMatrix,G.loopless]
  · intro i j
    simp only [FinGraph.adjMatrix,G.symm i j]
  · intro i j
    unfold FinGraph.adjMatrix
    split <;> simp [sgEntry,sgSign]
  · intro i j
    unfold FinGraph.adjMatrix
    split <;> norm_num

private theorem inc33 (G : FinGraph n) : sgInc G.adjMatrix G.incidence := by
  classical
  let H := G.incidence
  let A := G.adjMatrix
  have ne (e : G.edgeType) : e.val.1 ≠ e.val.2 := (show e.val.1 < e.val.2 from e.property.1).ne
  have pm (e : G.edgeType) : A e.val.1 e.val.2 = 1 := if_pos e.property.2
  have ent (i : Fin n) (e : G.edgeType) : H i e =
      if i = e.val.1 then 1 else if i = e.val.2 then -A e.val.1 e.val.2 else 0 := by
    rw [pm];rfl
  have mem (i : Fin n) (e : G.edgeType) : H i e ≠ 0 ↔ i = e.val.1 ∨ i = e.val.2 := by
    rw [ent,pm] <;> split_ifs <;> norm_num <;> tauto
  have sg (i : Fin n) (e : G.edgeType) : sgEntry (H i e) := by
    rw [ent,pm] <;> split_ifs <;> norm_num [sgEntry,sgSign]
  refine ⟨(pos33 G).1,sg,?_,?_⟩
  · intro e
    have hh (i : Fin n) : |G.incidence i e| =
        (if i = e.val.1 then (1:ℝ) else 0) + (if i = e.val.2 then 1 else 0) := by
      change |H i e| = _
      simp only [val_abs (sg i e),mem i e]
      have hn := ne e
      split_ifs <;> first | norm_num;done | grind
    simp_rw [hh]
    rw [Finset.sum_add_distrib]
    norm_num
  · intro i j hij
    let joins (e : G.edgeType) := (e.val.1 = i ∧ e.val.2 = j) ∨ (e.val.1 = j ∧ e.val.2 = i)
    have both (e : G.edgeType) : H i e ≠ 0 ∧ H j e ≠ 0 ↔ joins e := by
      rw [mem,mem]
      unfold joins
      grind
    constructor
    · have term (e : G.edgeType) : |G.incidence i e| * |G.incidence j e| =
          if joins e then (1:ℝ) else 0 := by
        change |H i e| * |H j e| = _
        simp only [← both e,val_abs (sg i e),val_abs (sg j e)]
        split_ifs <;> simp_all only [zero_mul,mul_zero,one_mul] <;> tauto
      simp_rw [term]
      by_cases h : G.adj i j = true
      · have ex : ∃ e, joins e := by
          rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun u => hij (Fin.ext u)) with t|t
          · exact ⟨⟨(i,j),t,h⟩,Or.inl ⟨rfl,rfl⟩⟩
          · exact ⟨⟨(j,i),t,(G.symm _ _).trans h⟩,Or.inr ⟨rfl,rfl⟩⟩
        obtain ⟨e,he⟩ := ex
        rw [sum_eq_single_of_mem e (mem_univ e)]
        · rw [if_pos he,val_abs (((pos33 G).1).2.2 i j),if_pos ((adj33 _ _ _).mp h)]
        · intro f _ hf
          apply if_neg
          intro h'
          apply hf
          apply Subtype.ext
          apply Prod.ext
          all_goals
            have a := e.property.1
            have b := f.property.1
            unfold joins at he h'
            grind
      · have no (e) : ¬ joins e := by
          rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
          · exact h e.property.2
          · exact h ((G.symm _ _).trans e.property.2)
        simp [no,not_not.mp (mt (adj33 _ _ _).mpr h)]
    · intro e hi hj
      have ht := (both e).mp ⟨hi,hj⟩
      change H i e * H j e = -A i j
      rw [ent,ent]
      rcases ht with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [(ne e).symm]
      · simp [(ne e).symm,show A e.val.2 e.val.1 = A e.val.1 e.val.2 from ((pos33 G).1).2.1 _ _]

private theorem lap33 (G : FinGraph n) : G.laplacian = sgL G.adjMatrix := by
  have d (i : Fin n) : (G.degree i : ℝ) = sgDeg G.adjMatrix i := by
    have ha (j : Fin n) : |G.adjMatrix i j| = if G.adj i j = true then (1:ℝ) else 0 := by
      cases q : G.adj i j <;> simp [FinGraph.adjMatrix,q]
    simp [FinGraph.degree,sgDeg,ha,← Finset.sum_filter]
  simp only [FinGraph.laplacian,FinGraph.degreeMatrix,sgL,sgD,d]

private theorem line33 (G : FinGraph n) : G.lineAdjacency = sgLine G.incidence := by
  rw [line18 (inc33 G),Matrix.smul_one_eq_diagonal]
  rfl

private theorem lineHerm33 {A : SgM V} {H : Matrix V E ℝ} (h : sgInc A H) :
    (sgLine H).IsHermitian := by
  rw [line18 h,Matrix.smul_one_eq_diagonal]
  exact (isHermitian_diagonal_iff.mpr fun _ => by rfl).sub (tgram18 _)

private theorem eig33 (M : SgM V) (h : M.IsHermitian) (l : List ℝ) :
    IsEigenList M l ↔ sgSpec M = ↑l := by
  have eq : polyProd l = ((l : Multiset ℝ).map fun x => Polynomial.X - Polynomial.C x).prod := by
    rw [Multiset.map_coe,Multiset.prod_coe];rfl
  rw [IsEigenList,eq]
  constructor
  · rintro ⟨_,t⟩
    rw [sgSpec,t,Polynomial.roots_multiset_prod_X_sub_C]
  · intro t
    have sz := card18 M h
    rw [t] at sz
    refine ⟨sz,?_⟩
    rw [← t,sgSpec,← h.splits_charpoly.eq_prod_roots_of_monic M.charpoly_monic]

private theorem eqL33 (G : FinGraph n) (e : Fin n ≃ V) (A : SgM V)
    (eq : ∀ i j, G.adjMatrix i j = A (e i) (e j)) :
    sgL A = Matrix.reindex e e (sgL G.adjMatrix) := by
  ext x y
  obtain ⟨i,rfl⟩ := e.surjective x
  obtain ⟨j,rfl⟩ := e.surjective y
  have deg : sgDeg A (e i) = sgDeg G.adjMatrix i := by
    rw [sgDeg,← e.sum_comp]
    simp [sgDeg,eq]
  simp [sgL,sgD,diagonal_apply,deg,eq]

private theorem getG33 (A : SgM V) (g : sgPositive A) (e : Fin n ≃ V) :
    ∃ G : FinGraph n, ∀ i j, G.adjMatrix i j = A (e i) (e j) := by
  classical
  let adj := fun i j => decide (A (e i) (e j) ≠ 0)
  have a (i j : Fin n) : adj i j = adj j i := by simp [adj,g.1.2.1 (e i) (e j)]
  have b (i : Fin n) : adj i i = false := by simp [adj,g.1.1]
  refine ⟨⟨adj,a,b⟩,?_⟩
  intro i j
  have h := g.2 (e i) (e j)
  rcases g.1.2.2 (e i) (e j) with he|he|he
  · simp [FinGraph.adjMatrix,adj,he]
  · simp [FinGraph.adjMatrix,adj,he]
  · linarith

private theorem sz33 (A : SgM V) (c : ℕ) (p : Multiset ℝ) (h : (sgL A).IsHermitian)
    (d : sgLData A c p) : p.card + c = Fintype.card V := by
  have sz := card18 _ h
  rw [d.1,Multiset.card_add,Multiset.card_replicate] at sz
  exact sz

private theorem list33 (p : List ℝ) (k : ℕ) :
    ((p.map (fun x : ℝ => 2 - x) ++ List.replicate k (2:ℝ)) : Multiset ℝ) =
      (p : Multiset ℝ).map (fun x => 2 - x) + Multiset.replicate k 2 := by
  rw [Multiset.map_coe,← Multiset.coe_replicate,Multiset.coe_add]

private theorem forward33 (T : Audit.A3636.claim_33) : Audit.A3636s33.claim_1 := by
  intro n m G hm
  subst m
  intro c extra l h hp hz mu
  let p := l.take (n-c)
  have c0 : sgC G.adjMatrix = c :=
    count33 G (Equiv.refl _) _ (pos33 G).1 (adj33 G)
  have spec : sgSpec (sgL G.adjMatrix) = ↑l := by
    rw [lap33] at h
    exact (eig33 _ (lap18 (inc33 G)) _).mp h
  have len : l.length = n := by simpa using h.1
  have cn : c ≤ n := by
    change G.componentCount ≤ n
    unfold FinGraph.componentCount
    exact (card_filter_le _ _).trans (le_of_eq (by simp))
  have zero : l.drop (n-c) = List.replicate c (0:ℝ) := by
    exact List.eq_replicate_iff.mpr ⟨by rw [List.length_drop,len];omega,hz⟩
  have dat : sgLData G.adjMatrix (sgC G.adjMatrix) p := by
    refine ⟨?_,fun x hx => hp x (Multiset.mem_coe.mp hx)⟩
    rw [spec,c0,← Multiset.coe_replicate,← zero,Multiset.coe_add]
    simp only [p,List.take_append_drop]
  have r := T _ _ _ _ (pos33 G) (inc33 G) _ dat
  unfold sgLineRes at r
  simp only [Fintype.card_fin,c0,← line33] at r
  have herm : G.lineAdjacency.IsHermitian := by rw [line33];exact lineHerm33 (inc33 G)
  refine ⟨(eig33 _ herm _).mpr ?_,?_,?_⟩
  · exact r.2.1.trans (list33 p extra).symm
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact r.2.2.1 _ (Multiset.mem_coe.mpr hx)
  · have he := r.2.2.2
    rw [sgEnergy,r.2.1,← list33,Multiset.map_coe,Multiset.sum_coe,
      Multiset.map_coe,Multiset.sum_coe] at he
    exact he

private theorem back33 (T : Audit.A3636s33.claim_1) : Audit.A3636.claim_33 := by
  classical
  intro V E _ _ _ _ A H g h p dat
  let e := (Fintype.equivFin V).symm
  obtain ⟨G,eq⟩ := getG33 A g e
  have ad (i j) : G.adj i j = true ↔ A (e i) (e j) ≠ 0 := by rw [adj33,eq]
  have c0 := count33 G e A g.1 ad
  have lap := eqL33 G e A eq
  obtain ⟨edge,line⟩ := compare18 (inc33 G) h e lap
  have sz := sz33 _ _ _ (lap18 h) dat
  let l := p.toList ++ List.replicate (sgC A) (0:ℝ)
  have eig : IsEigenList G.laplacian l := by
    rw [lap33,eig33 _ (lap18 (inc33 G)),sgSpec,← Matrix.charpoly_reindex e]
    unfold l
    rw [← lap,← Multiset.coe_add,Multiset.coe_replicate,Multiset.coe_toList]
    exact dat.1
  have len : Fintype.card V - G.componentCount = p.toList.length := by
    rw [← c0,Multiset.length_toList]
    omega
  have tk : l.take (Fintype.card V - G.componentCount) = p.toList := by
    rw [len];exact List.take_left
  have dp : l.drop (Fintype.card V - G.componentCount) = List.replicate (sgC A) 0 := by
    rw [len];exact List.drop_left
  have hp : ∀ x ∈ l.take (Fintype.card V - G.componentCount), 0 < x := by
    rw [tk];exact fun x hx => dat.2 x (Multiset.mem_toList.mp hx)
  have hz : ∀ x ∈ l.drop (Fintype.card V - G.componentCount), x = 0 := by
    rw [dp]
    intro x hx
    exact (List.mem_replicate.mp hx).2
  have t := T _ _ G edge.symm l eig hp hz
  dsimp only at t
  rw [tk,← c0,line33,eig33 _ (lineHerm33 (inc33 G)),line,list33,Multiset.coe_toList] at t
  have ct := card18 _ (lineHerm33 h)
  rw [t.1,Multiset.card_add,Multiset.card_map,Multiset.card_replicate] at ct
  refine ⟨by omega,t.1,?_,?_⟩
  · exact fun x hx => t.2.1 _ (List.mem_map.mpr ⟨x,Multiset.mem_toList.mpr hx,rfl⟩)
  · rw [sgEnergy,t.1]
    rw [← Multiset.coe_toList p,← list33,Multiset.map_coe,Multiset.sum_coe,
      Multiset.map_coe,Multiset.sum_coe]
    exact t.2.2

theorem solution : Audit.A3636.claim_33 ↔ Audit.A3636s33.claim_1 := by
  exact ⟨forward33,back33⟩

end Sub.S3636s33
