import Mathlib
import Audit.A3111
import Audit.A3111s3

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s3

open Finset Audit.A3111 Audit.A3111s3

private abbrev Edges {n} (G : SimpleGraph (Fin n)) :=
  {z : Fin n × Fin n // z.1 < z.2 ∧ G.Adj z.1 z.2}

private def represents {n m} (N : GM n m) (G : SimpleGraph (Fin n)) (e : Fin m ≃ Edges G) :=
  ∀ i j, N i j = if i = (e j).val.1 ∨ i = (e j).val.2 then 1 else 0

private theorem locate {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G)
    {x y} (h : G.Adj x y) : ∃ j, (e j).val = (x,y) ∨ (e j).val = (y,x) := by
  rcases lt_or_gt_of_ne h.ne with lt|gt
  · obtain ⟨j,eq⟩ := e.surjective ⟨(x,y),lt,h⟩
    exact ⟨j,Or.inl (congrArg Subtype.val eq)⟩
  · obtain ⟨j,eq⟩ := e.surjective ⟨(y,x),gt,h.symm⟩
    exact ⟨j,Or.inr (congrArg Subtype.val eq)⟩

private theorem linked {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (x y) : linkedN N x y ↔ G.Adj x y := by
  constructor
  · rintro ⟨ne,j,hx,hy⟩
    unfold represents at r
    simp [r] at hx hy
    replace hx : x = (e j).val.1 ∨ x = (e j).val.2 := or_iff_not_imp_left.mpr hx
    replace hy : y = (e j).val.1 ∨ y = (e j).val.2 := or_iff_not_imp_left.mpr hy
    have ha := (e j).property.2
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact (ne rfl).elim
    · exact ha
    · exact ha.symm
    · exact (ne rfl).elim
  · intro h
    obtain ⟨j,hj⟩ := locate e h
    unfold represents at r
    refine ⟨h.ne,j,?_⟩
    rcases hj with eq|eq <;> simp [r,eq]

private theorem simple {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) : SimpleN N := by
  refine ⟨fun j => ⟨_,_,(e j).property.1.ne,fun i => r i j⟩,?_⟩
  intro a b h
  have h₁ := congrFun h (e a).val.1
  have h₂ := congrFun h (e a).val.2
  unfold represents at r
  simp [Matrix.col_apply,r] at h₁ h₂
  have ha := (e a).property.1
  have hb := (e b).property.1
  apply e.injective
  apply Subtype.ext
  apply Prod.ext <;> omega

private theorem present {n m} (N : GM n m) (h : SimpleN N) :
    ∃ (G : SimpleGraph (Fin n)) (e : Fin m ≃ Edges G), represents N G e := by
  have ex (j : Fin m) : ∃ a b : Fin n, a < b ∧ ∀ i, N i j = if i = a ∨ i = b then 1 else 0 := by
    obtain ⟨a,b,ne,he⟩ := h.1 j
    rcases lt_or_gt_of_ne ne with hab|hba
    · exact ⟨a,b,hab,he⟩
    · exact ⟨b,a,hba,fun i => by simp only [he,or_comm]⟩
  choose a b hab r using ex
  let G : SimpleGraph (Fin n) := {
    Adj := linkedN N
    symm := ⟨by rintro x y ⟨ne,j,hx,hy⟩;exact ⟨ne.symm,j,hy,hx⟩⟩
    loopless := ⟨fun _ v => v.1 rfl⟩ }
  let e : Fin m → Edges G := fun i => ⟨(a i,b i),hab i,(hab i).ne,i,by simp [r],by simp [r]⟩
  have bij : Function.Bijective e := by
    constructor
    · intro i j eq
      have z : (a i,b i) = (a j,b j) := congrArg Subtype.val eq
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj z
      apply h.2
      funext x
      simp only [Matrix.col_apply,r,h₁,h₂]
    · rintro ⟨⟨x,y⟩,lt,ne,i,hx,hy⟩
      change x < y at lt
      change N x i = 1 at hx
      change N y i = 1 at hy
      simp [r] at hx hy
      have := hab i
      refine ⟨i,Subtype.ext ?_⟩
      change (a i,b i) = (x,y)
      apply Prod.ext <;> simp only <;> omega
  exact ⟨G,Equiv.ofBijective e bij,fun x j => r j x⟩

private theorem produce {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (N : GM n m) (e : Fin m ≃ Edges G), represents N G e := by
  classical
  let e := (Fintype.equivFin (Edges G)).symm
  exact ⟨_,Matrix.of (fun i j => if i = (e j).val.1 ∨ i = (e j).val.2 then 1 else 0),e,
    fun _ _ => rfl⟩

private theorem deg {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (x : Fin n) [DecidableRel G.Adj] :
    ∑ j, N x j = ((univ.filter (fun y => G.Adj x y)).card : ℝ) := by
  classical
  let I := univ.filter (fun j => x = (e j).val.1 ∨ x = (e j).val.2)
  let V := univ.filter (fun y => G.Adj x y)
  have ex (y) (hy : y ∈ V) := locate e ((mem_filter.mp hy).2)
  choose j hj using ex
  have eq : V.card = I.card := by
    apply card_bij j
    · intro y hy
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rcases hj y hy with h|h <;> simp [h]
    · intro y hy z hz h
      have a := hj y hy
      rw [h] at a
      have b := hj z hz
      rcases a with ha|ha <;> rcases b with hb|hb <;> (have q := Prod.mk.inj (ha.symm.trans hb);omega)
    · intro i hi
      obtain ⟨_,hx⟩ := mem_filter.mp hi
      have pair : ∃ y, G.Adj x y ∧ ((e i).val = (x,y) ∨ (e i).val = (y,x)) := by
        rcases hx with h|h
        · rw [h]
          exact ⟨_,(e i).property.2,Or.inl rfl⟩
        · rw [h]
          exact ⟨_,(e i).property.2.symm,Or.inr rfl⟩
      obtain ⟨y,hy,eq⟩ := pair
      have hv : y ∈ V := mem_filter.mpr ⟨mem_univ _,hy⟩
      refine ⟨y,hv,?_⟩
      apply e.injective
      apply Subtype.ext
      have a := (e i).property.1
      have b := (e (j y hv)).property.1
      rcases hj y hv with h|h <;> rcases eq with he|he <;> rw [h,he] <;> (rw [h] at b;rw [he] at a;simp only at a b;omega)
  unfold represents at r
  change _ = (V.card : ℝ)
  rw [eq]
  simp only [r]
  rw [← sum_filter]
  simp [I]

private theorem adj {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) [DecidableRel G.Adj] (x y) :
    adjN N x y = if G.Adj x y then 1 else 0 := by
  classical
  have zero (i j) (h : N i j ≠ 1) : N i j = 0 := by
    rw [r] at h ⊢
    split <;> simp_all
  have side (i j) (h : N i j = 1) : i = (e j).val.1 ∨ i = (e j).val.2 := by
    by_contra z
    rw [r,ite_eq_right z] at h
    exact zero_ne_one h
  simp only [adjN,Matrix.of_apply]
  by_cases ne : x = y
  · simp [ne]
  rw [ite_eq_right ne]
  by_cases ha : G.Adj x y
  · obtain ⟨_,j,hx,hy⟩ := (linked r _ _).mpr ha
    rw [ite_eq_left ha,sum_eq_single j]
    · rw [hx,hy,one_mul]
    · intro i _ hne
      by_cases tx : N x i = 1
      · by_cases ty : N y i = 1
        · have a := side _ _ tx
          have b := side _ _ ty
          have c := side _ _ hx
          have d := side _ _ hy
          have u := (e i).property.1
          have v := (e j).property.1
          apply (hne _).elim
          apply e.injective
          apply Subtype.ext
          apply Prod.ext <;> omega
        · rw [zero _ _ ty,mul_zero]
      · rw [zero _ _ tx,zero_mul]
    · simp
  · rw [ite_eq_right ha]
    apply sum_eq_zero
    intro i _
    by_cases tx : N x i = 1
    · have ty : N y i ≠ 1 := fun hy => ha ((linked r _ _).mp ⟨ne,i,tx,hy⟩)
      rw [zero _ _ ty,mul_zero]
    · rw [zero _ _ tx,zero_mul]



private noncomputable def includes {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G)
    (S : Finset (Fin m)) (u v : Fin n) : Bool := by
  classical
  exact decide (∃ i ∈ S, (e i).val = (u,v) ∨ (e i).val = (v,u))

private theorem inc {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G)
    (S : Finset (Fin m)) (u v : Fin n) :
    includes e S u v = true ↔ ∃ i ∈ S, (e i).val = (u,v) ∨ (e i).val = (v,u) := by
  classical
  exact decide_eq_true_iff

private theorem unique {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G)
    {i j u v} (h : (e i).val = (u,v) ∨ (e i).val = (v,u))
    (k : (e j).val = (u,v) ∨ (e j).val = (v,u)) : i = j := by
  apply e.injective
  apply Subtype.ext
  have a := (e i).property.1
  have b := (e j).property.1
  rcases h with r|r <;> rcases k with s|s <;> rw [r,s] <;> (rw [r] at a;rw [s] at b;simp only at a b;omega)

private theorem valid {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G)
    (S : Finset (Fin m)) (u v) (h : includes e S u v = true) : G.Adj u v := by
  obtain ⟨i,_,hi⟩ := (inc _ _ _ _).mp h
  have a := (e i).property.2
  rcases hi with q|q <;> rw [q] at a
  · exact a
  · exact a.symm

private theorem total {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G) (S : Finset (Fin m)) :
    (∑ x, ∑ y, if includes e S x y = true then (1 : ℕ) else 0) = 2 * S.card := by
  classical
  let f (x y : Fin n) (j : Fin m) := (if x = (e j).val.1 ∧ y = (e j).val.2 then (1:ℕ) else 0)
    + (if y = (e j).val.1 ∧ x = (e j).val.2 then 1 else 0)
  have localSum (x y) : (if includes e S x y = true then (1:ℕ) else 0) = ∑ j ∈ S, f x y j := by
    have zero (j) (a : ¬ ((e j).val = (x,y) ∨ (e j).val = (y,x))) : f x y j = 0 := by
      have hx : ¬ (x = (e j).val.1 ∧ y = (e j).val.2) :=
        fun t => a (Or.inl (Prod.ext t.1.symm t.2.symm))
      have hy : ¬ (y = (e j).val.1 ∧ x = (e j).val.2) :=
        fun t => a (Or.inr (Prod.ext t.1.symm t.2.symm))
      simp [f,hx,hy]
    by_cases h : includes e S x y = true
    · rw [ite_eq_left h]
      obtain ⟨i,hi,eq⟩ := (inc _ _ _ _).mp h
      rw [sum_eq_single_of_mem i hi (fun j _ hn => zero j (fun a => hn (unique e a eq)))]
      have ne := (valid e S x y h).ne
      rcases eq with t|t <;> simp [f,t,ne,Ne.symm ne]
    · rw [ite_eq_right h]
      exact (sum_eq_zero (fun j hj => zero j (fun a => h ((inc _ _ _ _).mpr ⟨j,hj,a⟩)))).symm
  have single (i : Fin m) : (∑ x, ∑ y, f x y i) = 2 := by
    have aux (a b : Fin n) : (∑ x : Fin n, ∑ y : Fin n,
        if x = a ∧ y = b then (1:ℕ) else 0) = 1 := by
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · simp
      · exact fun z _ hn => by simp [hn]
    simp only [f,sum_add_distrib]
    rw [aux,sum_comm,aux]
  simp_rw [localSum]
  calc
    _ = ∑ x, ∑ j ∈ S, ∑ y, f x y j := sum_congr rfl (fun x _ => sum_comm)
    _ = ∑ j ∈ S, ∑ x, ∑ y, f x y j := sum_comm
    _ = 2 * S.card := by simp [single,mul_comm]

private theorem connected {n m k} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (S : Picks m k) :
    connN (pickN N S) ↔ ∀ i j, Relation.ReflTransGen (fun x y => includes e S.val x y = true) i j := by
  have rel (x y) : linkedN (pickN N S) x y ↔ includes e S.val x y = true := by
    rw [inc]
    constructor
    · rintro ⟨ne,a,hx,hy⟩
      let j := S.val.orderIsoOfFin S.property a
      change N x j.val = 1 at hx
      change N y j.val = 1 at hy
      refine ⟨j.val,j.property,?_⟩
      have u : x = (e j.val).val.1 ∨ x = (e j.val).val.2 := by
        by_contra t
        rw [r,ite_eq_right t] at hx
        exact zero_ne_one hx
      have v : y = (e j.val).val.1 ∨ y = (e j.val).val.2 := by
        by_contra t
        rw [r,ite_eq_right t] at hy
        exact zero_ne_one hy
      rcases u with rfl|rfl <;> rcases v with rfl|rfl <;> simp_all
    · rintro ⟨i,hi,hq⟩
      obtain ⟨a,ha⟩ := (S.val.orderIsoOfFin S.property).surjective ⟨i,hi⟩
      have ne := (valid e S.val _ _ ((inc _ _ _ _).mpr ⟨i,hi,hq⟩)).ne
      refine ⟨ne,a,?_⟩
      unfold represents at r
      change N x (S.val.orderIsoOfFin S.property a).val = 1 ∧ N y (S.val.orderIsoOfFin S.property a).val = 1
      rw [ha]
      rcases hq with h|h <;> simp [r,h]
  constructor
  · intro h i j
    exact h (Relation.ReflTransGen (fun x y => includes e S.val x y = true) i)
      (fun x y a p => p.tail ((rel x y).mp a)) i .refl j
  · intro h U f i hi j
    have w := h i j
    induction w with
    | refl => exact hi
    | tail _ a ih => exact f _ _ ((rel _ _).mpr a) ih

private theorem size {n m} {N : GM (n+1) m} {G : SimpleGraph (Fin (n+1))}
    {e : Fin m ≃ Edges G} (r : represents N G e) :
    spanCountN N = spanningTreeCount (n+1) G := by
  classical
  let J := {S : Picks m n // connN (pickN N S)}
  let T := {M : Fin (n+1) → Fin (n+1) → Bool // IsSpanningTreeMatrix (n+1) G M}
  let extract (M : Fin (n+1) → Fin (n+1) → Bool) :=
    univ.filter (fun j => M (e j).val.1 (e j).val.2 = true)
  have back (S : Finset (Fin m)) : extract (includes e S) = S := by
    ext i
    simp only [extract,mem_filter,mem_univ,true_and,inc]
    constructor
    · rintro ⟨j,hj,h⟩
      have eq := unique e h (i := j) (j := i) (Or.inl rfl)
      exact eq ▸ hj
    · intro hi
      exact ⟨i,hi,Or.inl rfl⟩
  have forth (M : T) : includes e (extract M.val) = M.val := by
    obtain ⟨_,sym,sub,_,_⟩ := M.property
    funext x y
    rw [Bool.eq_iff_iff,inc]
    constructor
    · rintro ⟨j,hj,h⟩
      have a := (mem_filter.mp hj).2
      change M.val (e j).val.1 (e j).val.2 = true at a
      rcases h with h|h <;> rw [h] at a
      · exact a
      · exact (sym x y).trans a
    · intro h
      obtain ⟨j,hj⟩ := locate e (sub _ _ h)
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,hj⟩
      rcases hj with a|a <;> rw [a]
      · exact h
      · exact (sym _ _).trans h
  have tree (z : J) : IsSpanningTreeMatrix _ G (includes e z.val.val) := by
    refine ⟨?_,?_,valid _ _,(connected r _).mp z.property,?_⟩
    · intro i
      by_contra! hi
      exact (valid e z.val.val i i (by simpa using hi)).ne rfl
    · intro x y
      rw [Bool.eq_iff_iff,inc,inc]
      exact exists_congr fun _ => and_congr_right (fun _ => or_comm)
    · rw [total,z.val.property,Nat.add_sub_cancel]
  let F : J → T := fun z => ⟨_,tree z⟩
  have bij : Function.Bijective F := by
    constructor
    · intro s t eq
      have h : includes e s.val.val = includes e t.val.val := congrArg Subtype.val eq
      apply Subtype.ext
      apply Subtype.ext
      exact (back _).symm.trans ((congrArg extract h).trans (back _))
    · intro M
      have c := total e (extract M.val)
      rw [forth, M.property.2.2.2.2] at c
      let S : Picks m n := ⟨extract M.val,by omega⟩
      have conn : connN (pickN N S) := by
        apply (connected r _).mpr
        change ∀ i j, Relation.ReflTransGen (fun x y => includes e (extract M.val) x y = true) i j
        rw [forth]
        exact M.property.2.2.2.1
      exact ⟨⟨S,conn⟩,Subtype.ext (forth M)⟩
  unfold spanCountN spanningTreeCount
  rw [Set.ncard_ofPred,Nat.card_eq_fintype_card]
  exact Fintype.card_congr (Equiv.ofBijective F bij)

open Polynomial

private theorem spec {n} (M : GM n n) (x : Fin n → ℝ) :
    spectrumN M x ↔ Monotone x ∧ M.charpoly = ∏ i, (X - C (x i)) := by
  unfold spectrumN
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply Polynomial.funext
    intro t
    have q := h t
    rw [Matrix.smul_one_eq_diagonal] at q
    simpa only [Matrix.eval_charpoly,Matrix.scalar_apply,eval_prod,eval_sub,eval_X,eval_C] using q
  · intro h t
    have q := congrArg (Polynomial.eval t) h
    rw [Matrix.smul_one_eq_diagonal]
    simpa only [Matrix.eval_charpoly,Matrix.scalar_apply,eval_prod,eval_sub,eval_X,eval_C] using q

private theorem lap {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) : lN N = graphLaplacianMatrix n G := by
  classical
  unfold lN graphLaplacianMatrix
  congr 1
  · ext i j
    simp only [degN,graphDegreeMatrix,Matrix.diagonal_apply,graphDegree,deg r]
  · ext i j
    exact adj r i j

private theorem bridge {n m} {N : GM (n+1) m} {G : SimpleGraph (Fin (n+1))}
    {e : Fin m ≃ Edges G} (r : represents N G e) (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    ((spanCountN N : ℝ) = (minorN (lN N) i).det ∧
      (minorN (lN N) i).det = (∏ j : Fin n, x j.succ) / ((n:ℝ)+1)) ↔
    ((spanningTreeCount (n+1) G : ℝ) = principalMinor (n+1) (graphLaplacianMatrix (n+1) G) i ∧
      (spanningTreeCount (n+1) G : ℝ) =
        (∏ k : {k : Fin (n+1) // k ≠ 0}, x k.val) / ((↑(n+1 : ℕ)) : ℝ)) := by
  have prod : (∏ j : Fin n, x j.succ) = ∏ k : {k : Fin (n+1) // k ≠ 0}, x k.val := by
    rw [← Equiv.prod_comp (finSuccAboveEquiv (0 : Fin (n+1))) (fun k => x k.val)]
    change _ = ∏ j : Fin n, x (Fin.succAbove 0 j)
    simp [Fin.zero_succAbove]
  have det (M : GM (n+1) (n+1)) : (minorN M i).det = principalMinor (n+1) M i :=
    Matrix.det_submatrix_equiv_self (finSuccAboveEquiv i)
      (Matrix.of (fun (a b : {j : Fin (n+1) // j ≠ i}) => M a.val b.val))
  rw [size r,lap r,det,prod,Nat.cast_add,Nat.cast_one]
  exact ⟨fun ⟨a,b⟩ => ⟨a,a.trans b⟩,fun ⟨a,b⟩ => ⟨a,a.symm.trans b⟩⟩

theorem solution : Audit.A3111.claim_3 ↔ Audit.A3111s3.claim_1 := by
  constructor
  · intro h n hn G μ he hm hz i
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      obtain ⟨m,N,e,r⟩ := produce G
      have s : spectrumN (lN N) μ := by
        rw [spec,lap r]
        exact ⟨fun _ _ hij => hm _ _ hij,he⟩
      exact (bridge r μ i).mp (h n m N (simple r) μ s hz i)
  · intro h n m N hs x s hx i
    obtain ⟨G,e,r⟩ := present N hs
    rw [spec,lap r] at s
    exact (bridge r x i).mpr (h _ (Nat.succ_pos _) G x s.2 (fun _ _ hj => s.1 hj) hx i)

end Sub.S3111s3
