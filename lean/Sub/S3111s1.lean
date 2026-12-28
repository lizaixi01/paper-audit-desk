import Mathlib
import Audit.A3111
import Audit.A3111s1

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s1

open Finset Audit.A3111 Audit.A3111s1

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

private theorem bip {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) : twoN N ↔ IsBipartiteGraph G := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨fun i => decide (c i = 1),?_⟩
    intro i j a
    have eq := h i j ((linked r _ _).mpr a)
    rcases hc i with hi|hi <;> rcases hc j with hj|hj <;> (solve | norm_num [hi,hj] at eq | norm_num [hi,hj])
  · rintro ⟨c,h⟩
    refine ⟨fun i => if c i then 1 else -1,fun i => by cases h' : c i <;> simp [h'],?_⟩
    intro i j a
    have ne := h i j ((linked r _ _).mp a)
    cases hi : c i <;> cases hj : c j <;> (solve | norm_num [hi,hj] at ne | norm_num [hi,hj])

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

private theorem existsSpec {n} (M : GM n n) (h : M.IsHermitian) : ∃ x, spectrumN M x := by
  let x := h.eigenvalues
  refine ⟨x ∘ Tuple.sort x,(spec _ _).mpr ⟨Tuple.monotone_sort x,?_⟩⟩
  rw [h.charpoly_eq]
  exact (Equiv.prod_comp (Tuple.sort x) (fun i => X - C (x i))).symm

private theorem ordered {n} (M : GM n n) (x : Fin n → ℝ) (h : spectrumN M x) :
    M.charpoly.roots.sort (· ≤ ·) = List.ofFn x := by
  obtain ⟨mono,eq⟩ := (spec M x).mp h
  have roots : M.charpoly.roots = Multiset.map x univ.val := by
    rw [eq,Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]
  rw [roots,Fin.univ_val_map,Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq,← List.sortedLE_iff_pairwise]
  exact mono.sortedLE_ofFn

private theorem bridge {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) :
    (∀ x y, spectrumN (lN N) x → spectrumN (qN N) y → (twoN N ↔ x = y)) ↔
    (IsBipartiteGraph G ↔ (laplacianMatrix G).charpoly = (signlessLaplacianMatrix G).charpoly) := by
  classical
  have hd : degN N = degreeMatrix G := by
    ext i j
    simp only [degN,degreeMatrix,Matrix.diagonal_apply,graphDegree,deg r]
  have ha : adjN N = adjacencyMatrix G := by
    ext i j
    exact adj r i j
  have dh : (degN N).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases h : i = j
    · simp [degN,h]
    · simp [degN,Matrix.diagonal_apply,h,Ne.symm h]
  have ah : (adjN N).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp [adjN,mul_comm,eq_comm]
  unfold laplacianMatrix signlessLaplacianMatrix
  rw [← hd,← ha,← bip r]
  change _ ↔ (twoN N ↔ (lN N).charpoly = (qN N).charpoly)
  have eq (x y) (hx : spectrumN (lN N) x) (hy : spectrumN (qN N) y) :
      x = y ↔ (lN N).charpoly = (qN N).charpoly := by
    constructor
    · intro e
      rw [((spec _ _).mp hx).2,((spec _ _).mp hy).2,e]
    · intro e
      apply List.ofFn_inj.mp
      rw [← ordered _ _ hx,← ordered _ _ hy,e]
  constructor
  · intro h
    obtain ⟨x,hx⟩ := existsSpec (lN N) (dh.sub ah)
    obtain ⟨y,hy⟩ := existsSpec (qN N) (dh.add ah)
    exact (h _ _ hx hy).trans (eq _ _ hx hy)
  · exact fun h x y hx hy => h.trans (eq _ _ hx hy).symm

theorem solution : Audit.A3111.claim_1 ↔ Audit.A3111s1.claim_1 := by
  constructor
  · intro h n G
    cases n with
    | zero =>
      have e : laplacianMatrix G = signlessLaplacianMatrix G := by ext i;exact Fin.elim0 i
      rw [e]
      exact ⟨fun _ => rfl,fun _ => ⟨fun _ => false,fun i => Fin.elim0 i⟩⟩
    | succ n =>
      obtain ⟨m,N,e,r⟩ := produce G
      exact (bridge r).mp (h _ m (Nat.succ_pos n) N (simple r))
  · intro h n m _ N hs
    obtain ⟨G,e,r⟩ := present N hs
    exact (bridge r).mpr (h n G)

end Sub.S3111s1
