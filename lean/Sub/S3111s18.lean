import Mathlib
import Audit.A3111
import Audit.A3111s18

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s18

open Finset Audit.A3111 Audit.A3111s18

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

private noncomputable def inside {n} (G : SimpleGraph (Fin n)) (P : Finset (Fin n)) := by
  classical
  exact univ.filter (fun a : Fin n × Fin n => a.1 < a.2 ∧ G.Adj a.1 a.2 ∧ a.1 ∈ P ∧ a.2 ∈ P)

private theorem diag {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (P : Finset (Fin n)) (C : Finset (Fin m)) (h : closedN N P C) :
    ∀ j, ((e j).val.1 ∈ P ↔ j ∈ C) ∧ ((e j).val.2 ∈ P ↔ j ∈ C) := by
  intro j
  unfold represents at r
  exact ⟨h _ j (by simp [r]), h _ j (by simp [r])⟩

private theorem size {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (P : Finset (Fin n)) (C : Finset (Fin m)) (h : closedN N P C) :
    C.card = (inside G P).card := by
  classical
  have d := diag r P C h
  apply card_bij (fun j _ => (e j).val)
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(e j).property.1,(e j).property.2,(d j).1.mpr hj,(d j).2.mpr hj⟩
  · exact fun i _ j _ eq => e.injective (Subtype.ext eq)
  · intro z hz
    obtain ⟨_,lt,adj,hx,_⟩ := mem_filter.mp hz
    obtain ⟨j,hj⟩ := e.surjective ⟨z,lt,adj⟩
    exact ⟨j,(d j).1.mp (by rw [hj];exact hx),congrArg Subtype.val hj⟩

open SimpleGraph


private theorem edgeBound {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G)
    (c : G.ConnectedComponent) (P : Finset (Fin n)) (C : Finset (Fin m))
    (hp : ∀ x, x ∈ P ↔ x ∈ c.supp) (hc : ∀ j, j ∈ C ↔ (e j).val.1 ∈ c.supp) :
    P.card ≤ C.card + 1 := by
  classical
  have v : Nat.card c = P.card := by
    rw [← c.ncard_supp]
    have eq : c.supp = (P : Set _) := by ext x;exact (hp x).symm
    rw [eq,Set.ncard_coe_finset]
  have hu (i : ↥C) := (hc _).mp i.property
  have hv (i : ↥C) := (c.mem_supp_congr_adj (e i.val).property.2).mp (hu i)
  let a (i : ↥C) : c := ⟨(e i.val).val.1,hu i⟩
  let b (i : ↥C) : c := ⟨(e i.val).val.2,hv i⟩
  let f : ↥C → ↥(c.toSimpleGraph.edgeSet) := fun i =>
    ⟨s(a i,b i),(c.toSimpleGraph.mem_edgeSet).mpr ((c.toSimpleGraph_adj (hu i) (hv i)).mpr (e i.val).property.2)⟩
  have onto : Function.Surjective f := by
    rintro ⟨p,he⟩
    induction p using Sym2.inductionOn with
    | _ x y =>
      have h := (c.toSimpleGraph_adj x.property y.property).mp ((c.toSimpleGraph.mem_edgeSet).mp he)
      obtain ⟨j,eq⟩ := locate e h
      rcases eq with r|r
      · have hj := (hc j).mpr (by rw [r];exact x.property)
        let i : ↥C := ⟨j,hj⟩
        have ha : a i = x := Subtype.ext (congrArg Prod.fst r)
        have hb : b i = y := Subtype.ext (congrArg Prod.snd r)
        refine ⟨i,Subtype.ext ?_⟩
        change s(a i,b i) = s(x,y)
        rw [ha,hb]
      · have hj := (hc j).mpr (by rw [r];exact y.property)
        let i : ↥C := ⟨j,hj⟩
        have ha : a i = y := Subtype.ext (congrArg Prod.fst r)
        have hb : b i = x := Subtype.ext (congrArg Prod.snd r)
        refine ⟨i,Subtype.ext ?_⟩
        change s(a i,b i) = s(x,y)
        rw [ha,hb,Sym2.eq_swap]
  have z := Nat.card_le_card_of_surjective f onto
  rw [Nat.card_eq_fintype_card (α := ↥C),Fintype.card_coe] at z
  rw [← v]
  exact c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one.trans (Nat.add_le_add_right z _)

private theorem profile {n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    {N : GM n m} (r : represents N G e) : ∃ (d : ℕ) (v b a : Fin d → ℕ), profileN N v b a := by
  classical
  let d := Fintype.card G.ConnectedComponent
  let q : G.ConnectedComponent ≃ Fin d := Fintype.equivFin _
  let f (x : Fin n) := q (G.connectedComponentMk x)
  let g (j : Fin m) := f (e j).val.1
  let P (i : Fin d) := univ.filter fun x => f x = i
  let C (i : Fin d) := univ.filter fun j => g j = i
  let v (i) := (P i).card
  let b (i) := (C i).card
  let a (i) := b i + 1 - v i
  have hp (i x) : x ∈ P i ↔ x ∈ (q.symm i).supp := by
    simp [P,f,ConnectedComponent.mem_supp_iff,Equiv.eq_symm_apply]
  have hc (i j) : j ∈ C i ↔ (e j).val.1 ∈ (q.symm i).supp := by
    simp [C,g,f,ConnectedComponent.mem_supp_iff,Equiv.eq_symm_apply]
  refine ⟨d,v,b,a,⟨P,C,?_,?_,?_⟩,?_,?_,?_⟩
  · intro i
    let c := q.symm i
    refine ⟨⟨?_,?_,?_⟩,rfl,rfl⟩
    · obtain ⟨x⟩ := c.connected_toSimpleGraph.nonempty
      exact ⟨x.val,(hp i _).mpr x.property⟩
    · intro x j hne
      rw [hp,hc]
      have he : x = (e j).val.1 ∨ x = (e j).val.2 := by
        by_contra hn
        exact hne ((r _ _).trans (ite_eq_right hn))
      rcases he with rfl|rfl
      · rfl
      · exact (c.mem_supp_congr_adj (e j).property.2).symm
    · intro U step x hx h y hy
      have tx := (hp i x).mp hx
      have ty := (hp i y).mp hy
      have path := (reachable_iff_reflTransGen _ _).mp (c.reachable_toSimpleGraph tx ty)
      have travel {z : c} (p : Relation.ReflTransGen c.toSimpleGraph.Adj ⟨x,tx⟩ z) : U z.val := by
        induction p with
        | refl => exact h
        | @tail z w _ adj ih =>
          exact step _ ((hp i _).mpr z.property) _ ((hp i _).mpr w.property)
            ((linked r _ _).mpr ((c.toSimpleGraph_adj _ _).mp adj)) ih
      exact travel path
  · intro x
    exact ⟨f x,by simp [P],fun i hi => (mem_filter.mp hi).2.symm⟩
  · intro j
    exact ⟨g j,by simp [C],fun i hi => (mem_filter.mp hi).2.symm⟩
  · simpa [v,P] using sum_card_fiberwise_eq_card_filter univ univ f
  · simpa [b,C] using sum_card_fiberwise_eq_card_filter univ univ g
  · intro i
    have lower : v i ≤ b i + 1 := edgeBound e _ _ _ (hp i) (hc i)
    unfold a
    omega

private theorem transfer {n d} {G : SimpleGraph (Fin n)} {e : Fin n ≃ Edges G}
    {N : GM n n} {v b a : Fin d → ℕ} (r : represents N G e) (p : profileN N v b a) :
    ((∃ i, a i = 0) ∨ ((∀ i, a i = 1) ∧ evenIn N) ∨ ((∀ i, a i = 1) ∧ ¬ evenIn N)) ↔
    ((∃ x, claimIsTreeComponent G x) ∨
      ((∀ x, claimIsUnicyclicComponent G x) ∧ (∃ x, claimIsEvenUnicyclicComponent G x)) ∨
      (∀ x, claimIsOddUnicyclicComponent G x)) := by
  classical
  obtain ⟨⟨P,C,row,all,_⟩,_,_,rel⟩ := p
  have members (i x) (hx : x ∈ P i) : ∀ y, y ∈ P i ↔ claimConn G x y := by
    obtain ⟨_,hc,h⟩ := (row i).1
    intro y
    constructor
    · intro hy
      exact h (claimConn G x) (fun u _ w _ he path => Relation.ReflTransGen.tail path
        ((linked r _ _).mp he)) x hx .refl y hy
    · intro path
      unfold claimConn at path
      induction path with
      | refl => exact hx
      | tail _ edge ih =>
        obtain ⟨_,j,ha,hb⟩ := (linked r _ _).mpr edge
        exact (hc _ j (hb.symm ▸ one_ne_zero)).mpr ((hc _ j (ha.symm ▸ one_ne_zero)).mp ih)
  have card (i x) (hx : x ∈ P i) : claimInternalEdgeCount G {y | claimConn G x y} + 1 =
      Nat.card {y // claimConn G x y} + a i := by
    have seteq : {y | claimConn G x y} = (P i : Set _) := by
      ext y
      exact (members i x hx y).symm
    have count : claimInternalEdgeCount G {y | claimConn G x y} = (inside G (P i)).card := by
      rw [seteq]
      unfold claimInternalEdgeCount inside
      rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
      rfl
    have verts : Nat.card {y // claimConn G x y} = (P i).card := by
      rw [← Set.ncard_ofPred,seteq,Set.ncard_coe_finset]
    rw [count,verts,← size r _ _ (row i).1.2.1,(row i).2.1,(row i).2.2]
    exact rel i
  have ident (i x) (hx : x ∈ P i) :
      (a i = 0 ↔ claimIsTreeComponent G x) ∧ (a i = 1 ↔ claimIsUnicyclicComponent G x) := by
    have he := card i x hx
    unfold claimIsTreeComponent claimIsUnicyclicComponent
    omega
  have tree : (∃ i, a i = 0) ↔ ∃ x, claimIsTreeComponent G x := by
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨x,hx⟩ := (row i).1.1
      exact ⟨x,(ident i x hx).1.mp hi⟩
    · rintro ⟨x,hx⟩
      obtain ⟨i,hi,_⟩ := all x
      exact ⟨i,(ident i x hi).1.mpr hx⟩
  have uni : (∀ i, a i = 1) ↔ ∀ x, claimIsUnicyclicComponent G x := by
    constructor
    · intro h x
      obtain ⟨i,hi,_⟩ := all x
      exact (ident i x hi).2.mp (h i)
    · intro h i
      obtain ⟨x,hx⟩ := (row i).1.1
      exact (ident i x hx).2.mpr (h x)
  rw [tree,uni,← and_or_left]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨h,_⟩
    by_cases hex : ∃ x, claimIsEvenUnicyclicComponent G x
    · exact Or.inl ⟨h,hex⟩
    · exact Or.inr (fun x => ⟨h x,fun q => hex ⟨x,h x,q⟩⟩)
  · intro h
    refine ⟨?_,Classical.em _⟩
    exact h.elim And.left (fun t x => (t x).1)

theorem solution : Audit.A3111.claim_18 ↔ Audit.A3111s18.claim_1 := by
  classical
  constructor
  · intro h n G cnt
    have sz : Fintype.card (Fin n) = Fintype.card (Edges G) := by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
      exact cnt.symm
    let e := Fintype.equivOfCardEq sz
    let N : GM n n := Matrix.of (fun x j => if x = (e j).val.1 ∨ x = (e j).val.2 then 1 else 0)
    have r : represents N G e := fun _ _ => rfl
    obtain ⟨d,v,b,a,p⟩ := profile r
    exact (transfer r p).mp (h n d N v b a (simple r) p)
  · intro h n d N v b a hs p
    obtain ⟨G,e,r⟩ := present N hs
    have sz : claimEdgeCount G = n := by
      change Nat.card (Edges G) = n
      rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]
    exact (transfer r p).mpr (h n G sz)

end Sub.S3111s18
