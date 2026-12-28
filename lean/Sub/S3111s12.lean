import Mathlib
import Audit.A3111
import Audit.A3111s12

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s12

open Finset Audit.A3111 Audit.A3111s12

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

private theorem diag {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (P : Finset (Fin n)) (C : Finset (Fin m)) (h : closedN N P C) :
    ∀ j, ((e j).val.1 ∈ P ↔ j ∈ C) ∧ ((e j).val.2 ∈ P ↔ j ∈ C) := by
  intro j
  unfold represents at r
  exact ⟨h _ j (by simp [r]), h _ j (by simp [r])⟩

open SimpleGraph


private theorem nextAdj {r : ℕ} (a b : Fin (r+3)) :
    (cycleGraph (r+3)).Adj a b ↔ a = b+1 ∨ b = a+1 := by
  rw [cycleGraph_adj,sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm (1 : Fin (r+3)) b,add_comm (1 : Fin (r+3)) a]

private theorem notSame {r : ℕ} (x : Fin (r+3)) : x ≠ x+1 :=
  ((nextAdj x _).mpr (Or.inr rfl)).ne

private theorem notBack {r : ℕ} (x y : Fin (r+3)) (a : x = y+1) (b : y = x+1) : False := by
  have ha := congrArg Fin.val a
  have hb := congrArg Fin.val b
  rw [Fin.val_add_one] at ha hb
  simp only [Fin.ext_iff,Fin.val_last] at ha hb
  split at ha <;> split at hb <;> omega

private theorem edgeInj {r : ℕ} (x y : Fin (r+3))
    (e : ({x,x+1} : Finset _) = {y,y+1}) : x = y := by
  have h : x ∈ ({y,y+1} : Finset _) := by rw [← e];simp
  have k : y ∈ ({x,x+1} : Finset _) := by rw [e];simp
  simp only [mem_insert,mem_singleton] at h k
  rcases h with eq|h
  · exact eq
  rcases k with eq|k
  · exact eq.symm
  exact (notBack _ _ h k).elim

private theorem entry {r : ℕ} (i j : Fin (r+3)) :
    cycleEntry (r+3) i j = if i = j ∨ i = j+1 then 1 else 0 := by
  unfold cycleEntry
  have eq : i.val = j.val ∨ i.val = j.val + 1 ∧ j.val + 1 < r+3 ∨
      j.val + 1 = r+3 ∧ i.val = 0 ↔ i = j ∨ i = j+1 := by
    simp only [Fin.ext_iff,Fin.val_add_one,Fin.val_last]
    split <;> omega
  simp only [eq]

private theorem ccSize {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G)
    (c : G.ConnectedComponent) (P : Finset (Fin n)) (C : Finset (Fin m))
    (hp : ∀ x, x ∈ P ↔ x ∈ c.supp) (hc : ∀ j, j ∈ C ↔ (e j).val.1 ∈ c.supp) :
    Nat.card c = P.card ∧ Nat.card c.toSimpleGraph.edgeSet = C.card := by
  classical
  have v : Nat.card c = P.card := by
    rw [← c.ncard_supp]
    have eq : c.supp = (P : Set (Fin n)) := by ext x;exact (hp x).symm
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
  have inj : Function.Injective f := by
    intro i j eq
    have z : s(a i,b i) = s(a j,b j) := congrArg Subtype.val eq
    rcases Sym2.eq_iff.mp z with ⟨u,w⟩|⟨u,w⟩
    · exact Subtype.ext (e.injective (Subtype.ext (Prod.ext (congrArg Subtype.val u) (congrArg Subtype.val w))))
    · have le : (a i).val < (b i).val := (e i.val).property.1
      rw [u,w] at le
      exact ((e j.val).property.1.not_ge le.le).elim
  refine ⟨v,?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩),Nat.card_eq_fintype_card,Fintype.card_coe]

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
    obtain ⟨sv,se⟩ := ccSize e _ _ _ (hp i) (hc i)
    have lower : v i ≤ b i + 1 := by
      unfold v b
      rw [← sv,← se]
      exact (q.symm i).connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    unfold a
    omega

private theorem nxt {r} (i : Fin (r+3)) : NextIndex i = i+1 := by
  apply Fin.ext
  rw [Fin.val_add_one]
  unfold NextIndex
  simp only [Fin.ext_iff,Fin.val_last]
  split <;> split <;> simp only <;> omega

private theorem outside {n m k} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    {N : GM n m} (r : represents N G e) (f : Fin (k+3) ↪ Fin n)
    (step : ∀ i, G.Adj (f i) (f (i+1))) :
    ∃ S, cyclicEdges N S (univ.image f) k := by
  have pick (i) : ∃ j, (e j).val = (f i,f (i+1)) ∨ (e j).val = (f (i+1),f i) := locate e (step i)
  choose j hj using pick
  have edge (i t) : N (f i) (j t) = cycleEntry (k+3) i t := by
    rw [r,entry]
    rcases hj t with h|h <;> simp only [h,f.injective.eq_iff,or_comm]
  have inj : Function.Injective j := by
    intro i t eq
    apply edgeInj
    ext a
    have h := edge a i
    rw [eq,edge,entry,entry] at h
    simp only [mem_insert,mem_singleton]
    by_cases x : a = i ∨ a = i+1 <;> by_cases y : a = t ∨ a = t+1 <;>
      (solve | simp [x,y] at h | simp [x,y])
  let z : Fin (k+3) ↪ Fin m := ⟨j,inj⟩
  exact ⟨_,f,z,rfl,rfl,edge⟩

private theorem even {n} {G : SimpleGraph (Fin (n+1))} {e : Fin n ≃ Edges G}
    {N : GM (n+1) n} (r : represents N G e) :
    (evenIn N ↔ HasEvenCycleWithOutsideVertex G) ∧ (¬evenIn N ↔ HasNoEvenCycle G) := by
  classical
  have fw : evenIn N → HasEvenCycleWithOutsideVertex G := by
    rintro ⟨S,V,k,⟨f,j,_,_,h⟩,ev⟩
    have le := Fintype.card_le_of_injective j j.injective
    simp only [Fintype.card_fin] at le
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
      (s := univ.image f) (t := univ) (by rw [card_image_of_injective _ f.injective,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin];omega)
    refine ⟨k+3,f,v,by omega,Nat.even_iff.mp ev,f.injective,?_,?_⟩
    · intro i
      rw [nxt]
      apply (linked r _ _).mp
      exact ⟨f.injective.ne (notSame i),j i,by rw [h,entry];simp,by rw [h,entry];simp⟩
    · exact fun i t => hv (mem_image.mpr ⟨i,mem_univ _,t⟩)
  have bw (k) (f : Fin k → Fin (n+1)) (hk : 3 ≤ k) (ev : k%2 = 0)
      (hi : Function.Injective f) (step : ∀ i, G.Adj (f i) (f (NextIndex i))) : evenIn N := by
    obtain ⟨k,rfl⟩ : ∃ u, k = u+3 := ⟨k-3,by omega⟩
    simp only [nxt] at step
    obtain ⟨S,hs⟩ := outside r (k := k) ⟨f,hi⟩ step
    exact ⟨S,_,_,hs,Nat.even_iff.mpr ev⟩
  refine ⟨⟨fw,?_⟩,?_,?_⟩
  · rintro ⟨k,f,_,hk,ev,hi,step,_⟩
    exact bw k f hk ev hi step
  · rintro nh E ⟨k,f,hk,ev,hi,step,_,_⟩
    exact nh (bw k f hk ev hi step)
  · intro nh he
    obtain ⟨k,f,_,hk,ev,hi,step,_⟩ := fw he
    exact nh _ ⟨k,f,hk,ev,hi,step,fun _ => trivial,rfl⟩

private theorem pairEq {n} {a b u v : Fin n} :
    OrderedPair a b = OrderedPair u v ↔ s(a,b) = s(u,v) := by
  unfold OrderedPair
  rw [Sym2.eq_iff]
  split <;> split <;> simp only [Prod.mk.injEq] <;> omega

private theorem around {r} : (cycleGraph (r+3)).IsCycles := by
  intro v _
  apply Set.ncard_eq_two.mpr
  refine ⟨v-1,v+1,fun h => notBack v (v-1) (sub_add_cancel _ _).symm h,?_⟩
  ext w
  rw [mem_neighborSet,nextAdj]
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  exact or_congr (by rw [eq_sub_iff_add_eq,eq_comm]) Iff.rfl

private theorem safeDrop {X : Type} {H : SimpleGraph X} {k} (f : Fin k → X) (hk : 3 ≤ k)
    (hi : Function.Injective f) (step : ∀ i, H.Adj (f i) (f (NextIndex i))) (i) :
    ¬H.IsBridge s(f i,f (NextIndex i)) := by
  obtain ⟨k,rfl⟩ : ∃ u, k = u+3 := ⟨k-3,by omega⟩
  simp only [nxt] at step ⊢
  let T := cycleGraph (k+3)
  have hom {x y} (h : T.Adj x y) : H.Adj (f x) (f y) := by
    rcases (nextAdj _ _).mp h with a|a
    · rw [a]
      exact (step _).symm
    · rw [a]
      exact step _
  let g : T.deleteEdges {s(i,i+1)} →g H.deleteEdges {s(f i,f (i+1))} :=
    ⟨f,by
      intro x y h
      obtain ⟨h,he⟩ := deleteEdges_adj.mp h
      exact deleteEdges_adj.mpr ⟨hom h,fun q => he (Sym2.map.injective hi
        (show Sym2.map f s(x,y) = Sym2.map f s(i,i+1) from q))⟩⟩
  rw [isBridge_iff,not_not]
  exact Reachable.map g (around.reachable_deleteEdges ((nextAdj i _).mpr (Or.inr rfl)))

private theorem copy {X : Type} {H : SimpleGraph X} {k : ℕ} {v : Fin k → X}
    (hk : 3 ≤ k) (hi : Function.Injective v) (step : ∀ i, H.Adj (v i) (v (NextIndex i))) :
    ¬ H.IsAcyclic := by
  intro h
  obtain ⟨k,rfl⟩ : ∃ u, k = u+3 := ⟨k-3,by omega⟩
  apply (isAcyclic_iff_free_cycleGraph.mp h) _ hk
  refine ⟨⟨⟨v,?_⟩,hi⟩⟩
  intro i j a
  simp only [nxt] at step
  rcases (nextAdj i j).mp a with q|q
  · rw [q]
    exact (step _).symm
  · rw [q]
    exact step _

private theorem ring {X : Type} {H : SimpleGraph X} (h : ¬H.IsAcyclic) :
    ∃ (k : ℕ) (v : Fin k → X), 3 ≤ k ∧ Function.Injective v ∧
      ∀ i, H.Adj (v i) (v (NextIndex i)) := by
  obtain ⟨x,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp h
  obtain ⟨k,hk⟩ : ∃ k, p.length = k+3 :=
    ⟨p.length-3,by have := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2;omega⟩
  obtain ⟨cp⟩ := (cycleGraph_isContained_iff (G := H) (show 2 < k+3 by omega)).mpr ⟨x,p,hp,hk⟩
  refine ⟨_,cp.toHom,by omega,cp.injective,?_⟩
  intro i
  rw [nxt]
  exact cp.toHom.map_adj ((nextAdj _ _).mpr (Or.inr rfl))

private theorem cycles {n} {G : SimpleGraph (Fin n)} (c : G.ConnectedComponent)
    (t : ℕ) (eq : Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c + t) :
    let R := CycleEdgeSetIn G c.supp
    (t = 0 ↔ ∀ E, ¬R E) ∧ (t = 1 ↔ ∃! E, R E) ∧
      (2 ≤ t ↔ ∃ E F, R E ∧ R F ∧ E ≠ F) := by
  classical
  let R := CycleEdgeSetIn G c.supp
  let H := c.toSimpleGraph
  let proj (x : c) := x.val
  have nc (l) (v : Fin l → c) (hl : 3 ≤ l) (inj : Function.Injective v)
      (a : ∀ i, H.Adj (v i) (v (NextIndex i))) : R (CycleEdges (proj ∘ v)) :=
    ⟨_,_,hl,Subtype.val_injective.comp inj,a,fun i => (v i).property,rfl⟩
  have zero : t = 0 ↔ ∀ E, ¬ R E := by
    constructor
    · rintro z E ⟨k,f,hk,hi,ha,hv,_⟩
      change Nat.card H.edgeSet + 1 = _ at eq
      have ht : H.IsTree := isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph,by omega⟩
      let v : Fin k → c := fun i => ⟨f i,hv i⟩
      exact copy (H := H) (v := v) hk (fun _ _ h => hi (congrArg Subtype.val h)) ha ht.isAcyclic
    · intro z
      have ha : H.IsAcyclic := by
        by_contra h
        obtain ⟨k,v,hk,hi,hv⟩ := ring h
        exact z _ (nc k v hk hi hv)
      have hc := (isTree_iff_connected_and_card.mp (show H.IsTree from ⟨c.connected_toSimpleGraph,ha⟩)).2
      change Nat.card H.edgeSet + 1 = _ at eq
      omega
  have drop {k} (f : Fin k → c) (i : Fin k) (E : Finset (Fin n × Fin n)) (he : R E)
      (hout : OrderedPair (f i).val (f (NextIndex i)).val ∉ E) :
      ¬ (H.deleteEdges {s(f i,f (NextIndex i))}).IsAcyclic := by
    obtain ⟨l,u,hl,hi,ha,hv,rfl⟩ := he
    let v : Fin l → c := fun j => ⟨u j,hv j⟩
    apply copy (v := v) hl (fun _ _ h => hi (congrArg Subtype.val h))
    intro j
    refine deleteEdges_adj.mpr ⟨ha j,?_⟩
    intro mem
    have ee : s(v j,v (NextIndex j)) = s(f i,f (NextIndex i)) := mem
    exact hout (mem_image.mpr ⟨j,mem_univ _,pairEq.mpr (congrArg (Sym2.map proj) ee)⟩)
  have one (ht : t = 1) {E F} (a : R E) (b : R F) : E ⊆ F := by
    obtain ⟨k,y,hk,hi,ha,hv,rfl⟩ := a
    let v : Fin k → c := fun i => ⟨y i,hv i⟩
    have inj : Function.Injective v := fun _ _ h => hi (congrArg Subtype.val h)
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    by_contra bad
    apply drop v i _ b bad
    have hE : s(v i,v (NextIndex i)) ∈ H.edgeSet := (H.mem_edgeSet).mpr (ha i)
    have htree : (H.deleteEdges {s(v i,v (NextIndex i))}).IsTree := by
      refine isTree_iff_connected_and_card.mpr
        ⟨c.connected_toSimpleGraph.preconnected.connected_deleteEdges_of_not_isBridge
          (safeDrop v hk inj ha i),?_⟩
      rw [edgeSet_deleteEdges,Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_add_one hE]
      change Nat.card H.edgeSet + 1 = _ at eq
      rw [← Nat.card_coe_set_eq]
      omega
    exact htree.isAcyclic
  have two (ht : 2 ≤ t) : ∃ E F, R E ∧ R F ∧ E ≠ F := by
    have ha : ¬H.IsAcyclic := by
      intro h
      have hc := (isTree_iff_connected_and_card.mp (show H.IsTree from ⟨c.connected_toSimpleGraph,h⟩)).2
      change Nat.card H.edgeSet + 1 = _ at eq
      omega
    obtain ⟨k,f,hk,hi,hf⟩ := ring ha
    let i : Fin k := ⟨0,by omega⟩
    have hE : s(f i,f (NextIndex i)) ∈ H.edgeSet := (H.mem_edgeSet).mpr (hf i)
    let D := H.deleteEdges {s(f i,f (NextIndex i))}
    have hD : ¬ D.IsAcyclic := by
      intro h
      have cn : D.Connected := c.connected_toSimpleGraph.preconnected.connected_deleteEdges_of_not_isBridge
        (safeDrop f hk hi hf i)
      have hc := (isTree_iff_connected_and_card.mp (show D.IsTree from ⟨cn,h⟩)).2
      unfold D at hc
      rw [edgeSet_deleteEdges,Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_add_one hE,
        ← Nat.card_coe_set_eq] at hc
      change Nat.card H.edgeSet + 1 = _ at eq
      omega
    obtain ⟨l,u,hl,hu,step⟩ := ring hD
    refine ⟨_,_,nc _ f hk hi hf,nc _ u hl hu (fun j => (deleteEdges_adj.mp (step j)).1),?_⟩
    intro same
    have here : OrderedPair (proj (f i)) (proj (f (NextIndex i))) ∈ CycleEdges (proj ∘ f) :=
      mem_image.mpr ⟨i,mem_univ _,rfl⟩
    rw [same] at here
    obtain ⟨j,_,hj⟩ := mem_image.mp here
    exact (deleteEdges_adj.mp (step j)).2
      (Sym2.map.injective (show Function.Injective proj from Subtype.val_injective) (pairEq.mp hj))
  refine ⟨zero,⟨?_,?_⟩,⟨two,?_⟩⟩
  · intro ht
    have non := mt zero.mpr (show t ≠ 0 by omega)
    push Not at non
    obtain ⟨E,hE⟩ := non
    exact ⟨E,hE,fun F hF => Finset.Subset.antisymm (one ht hF hE) (one ht hE hF)⟩
  · intro h
    have nz : t ≠ 0 := fun he => (zero.mp he) _ h.exists.choose_spec
    by_contra high
    obtain ⟨E,F,hE,hF,ne⟩ := two (by omega)
    exact ne (h.unique hE hF)
  · rintro ⟨E,F,hE,hF,ne⟩
    by_contra! low
    have ht : t = 1 := by
      have : t ≠ 0 := fun h => (zero.mp h) E hE
      omega
    exact ne (Finset.Subset.antisymm (one ht hE hF) (one ht hF hE))

private theorem total {n} (G : SimpleGraph (Fin n)) : G.edgeSet.ncard = Nat.card (Edges G) := by
  classical
  let f : Edges G → ↥G.edgeSet :=
    fun a => ⟨s(a.val.1,a.val.2),(G.mem_edgeSet).mpr a.property.2⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j h
      have z : s(i.val.1,i.val.2) = s(j.val.1,j.val.2) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp z with ⟨a,b⟩|⟨a,b⟩
      · exact Subtype.ext (Prod.ext a b)
      · have hi := i.property.1
        rw [a,b] at hi
        exact (j.property.1.not_ge hi.le).elim
    · rintro ⟨p,he⟩
      induction p using Sym2.inductionOn with
      | _ x y =>
        have h := (G.mem_edgeSet).mp he
        rcases lt_or_gt_of_ne h.ne with lt|gt
        · exact ⟨⟨(x,y),lt,h⟩,rfl⟩
        · exact ⟨⟨(y,x),gt,h.symm⟩,Subtype.ext Sym2.eq_swap⟩
  exact Nat.card_congr (Equiv.ofBijective f bij).symm

private theorem ordinary {n} {G : SimpleGraph (Fin n)} {P E}
    (h : OddCycleEdgeSetIn G P E) : CycleEdgeSetIn G P E := by
  obtain ⟨k,f,hk,_,hi,adj,sub,eq⟩ := h
  exact ⟨k,f,hk,hi,adj,sub,eq⟩

private theorem oddOf {n} {G : SimpleGraph (Fin n)} {P E} (h : HasNoEvenCycle G)
    (u : CycleEdgeSetIn G P E) : OddCycleEdgeSetIn G P E := by
  obtain ⟨k,f,hk,hi,adj,sub,eq⟩ := u
  have ne : ¬ k%2 = 0 := fun even' => h _ ⟨k,f,hk,even',hi,adj,fun _ => trivial,eq⟩
  exact ⟨k,f,hk,by omega,hi,adj,sub,eq⟩

private theorem bridge {n d} {G : SimpleGraph (Fin (n+1))} {e : Fin n ≃ Edges G}
    {N : GM (n+1) n} {v b a : Fin d → ℕ} (r : represents N G e) (p : profileN N v b a) :
    ((d = 1 ∧ treesN a = 1) ∨
     (∃ S V k, cyclicEdges N S V k ∧ Even (k+3) ∧ ∃ i, i ∉ V) ∨
     (¬ evenIn N ∧ (∃ i, 2 ≤ a i) ∧ 2 ≤ treesN a) ∨ (tuN N a ∧ treesN a = 1)) ↔
    (IsTreeGraph G ∨ HasEvenCycleWithOutsideVertex G ∨
     (HasNoEvenCycle G ∧ (∃ u, HasAtLeastTwoOddCyclesInComponent G u) ∧
       HasAtLeastTwoTreeComponents G) ∨ (IsTUGraph G ∧ HasExactlyOneTreeComponent G)) := by
  classical
  obtain ⟨⟨P,C,row,all,_⟩,_,_,rel⟩ := p
  have out (ev : evenIn N) : ∃ S V k, cyclicEdges N S V k ∧ Even (k+3) ∧ ∃ i, i ∉ V := by
    obtain ⟨S,V,k,h,hev⟩ := ev
    refine ⟨S,V,k,h,hev,?_⟩
    obtain ⟨f,j,rfl,_,_⟩ := h
    have le := Fintype.card_le_of_injective j j.injective
    simp only [Fintype.card_fin] at le
    obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
      (s := univ.image f) (t := univ) (by rw [card_image_of_injective _ f.injective,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin];omega)
    exact ⟨x,hx⟩
  by_cases ev : evenIn N
  · exact ⟨fun _ => Or.inr (Or.inl ((even r).1.mp ev)),fun _ => Or.inr (Or.inl (out ev))⟩
  have no := (even r).2.mp ev
  have members (i x) (hx : x ∈ P i) : ∀ y, y ∈ P i ↔ Reach G x y := by
    obtain ⟨_,hc,h⟩ := (row i).1
    intro y
    constructor
    · intro hy
      exact h (Reach G x) (fun u _ w _ he path => Relation.ReflTransGen.tail path
        ((linked r _ _).mp he)) x hx .refl y hy
    · intro path
      unfold Reach at path
      induction path with
      | refl => exact hx
      | tail _ edge ih =>
        obtain ⟨_,j,ha,hb⟩ := (linked r _ _).mpr edge
        exact (hc _ j (hb.symm ▸ one_ne_zero)).mpr ((hc _ j (ha.symm ▸ one_ne_zero)).mp ih)
  have key (i j x y) (hx : x ∈ P i) (hy : y ∈ P j) : Reach G x y ↔ i = j := by
    rw [← members i x hx]
    exact ⟨fun h => (all y).unique h hy,fun e => e.symm ▸ hy⟩
  have types (i x) (hx : x ∈ P i) : (a i = 0 ↔ IsTreeComponent G x) ∧
      (a i = 1 ↔ IsOddUnicyclicComponent G x) ∧
      (2 ≤ a i ↔ HasAtLeastTwoOddCyclesInComponent G x) := by
    let c := G.connectedComponentMk x
    have eq : Component G x = c.supp := by
      ext y
      rw [ConnectedComponent.mem_supp_iff]
      exact (reachable_iff_reflTransGen x y).symm.trans (ConnectedComponent.eq.symm.trans eq_comm)
    have hp (y) : y ∈ P i ↔ y ∈ c.supp := by rw [← eq];exact members _ _ hx _
    have hc (j) : j ∈ C i ↔ (e j).val.1 ∈ c.supp :=
      ((diag r _ _ (row i).1.2.1 j).1.symm.trans (hp _))
    obtain ⟨u,w⟩ := ccSize e c _ _ hp hc
    have sz : Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c + a i := by
      rw [u,w,(row i).2.2,(row i).2.1]
      exact rel i
    obtain ⟨h0,h1,h2⟩ := cycles c (a i) sz
    unfold IsTreeComponent IsOddUnicyclicComponent HasAtLeastTwoOddCyclesInComponent
    rw [eq,h1,h2]
    refine ⟨h0,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · rintro ⟨E,h,u⟩
      exact ⟨E,oddOf no h,u⟩
    · rintro ⟨E,h,u⟩
      exact ⟨E,ordinary h,u⟩
    · rintro ⟨E,F,h,t,ne⟩
      exact ⟨E,F,oddOf no h,oddOf no t,ne⟩
    · rintro ⟨E,F,h,t,ne⟩
      exact ⟨E,F,ordinary h,ordinary t,ne⟩
  have one : treesN a = 1 ↔ HasExactlyOneTreeComponent G := by
    unfold treesN
    rw [card_eq_one]
    constructor
    · rintro ⟨i,h⟩
      obtain ⟨x,hx⟩ := (row i).1.1
      have z : ∀ j, a j = 0 ↔ j = i := fun j => by
        rw [← mem_singleton (a := i) (b := j),← h,mem_filter]
        simp
      refine ⟨x,(types _ _ hx).1.mp ((z _).mpr rfl),?_⟩
      intro y hy
      obtain ⟨j,hj,_⟩ := all y
      exact (key _ _ _ _ hx hj).mpr ((z j).mp ((types _ _ hj).1.mpr hy)).symm
    · rintro ⟨x,hx,h⟩
      obtain ⟨i,hi,_⟩ := all x
      refine ⟨i,?_⟩
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      constructor
      · intro hj
        obtain ⟨y,hy⟩ := (row j).1.1
        exact ((key _ _ _ _ hi hy).mp (h y ((types _ _ hy).1.mp hj))).symm
      · rintro rfl
        exact (types _ _ hi).1.mpr hx
  have two : 2 ≤ treesN a ↔ HasAtLeastTwoTreeComponents G := by
    change 1 < (univ.filter fun j => a j = 0).card ↔ _
    rw [one_lt_card]
    constructor
    · rintro ⟨i,hi,j,hj,ne⟩
      obtain ⟨x,hx⟩ := (row i).1.1
      obtain ⟨y,hy⟩ := (row j).1.1
      exact ⟨x,y,(types _ _ hx).1.mp (mem_filter.mp hi).2,(types _ _ hy).1.mp (mem_filter.mp hj).2,
        fun h => ne ((key _ _ _ _ hx hy).mp h)⟩
    · rintro ⟨x,y,hx,hy,ne⟩
      obtain ⟨i,hi,_⟩ := all x
      obtain ⟨j,hj,_⟩ := all y
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(types _ _ hi).1.mpr hx⟩,j,
        mem_filter.mpr ⟨mem_univ _,(types _ _ hj).1.mpr hy⟩, fun he => ne ((key _ _ _ _ hi hj).mpr he)⟩
  have tu : tuN N a ↔ IsTUGraph G := by
    constructor
    · intro h x
      obtain ⟨i,hi,_⟩ := all x
      have le := h.2 i
      exact (show a i = 0 ∨ a i = 1 by omega).imp (types i x hi).1.mp (types i x hi).2.1.mp
    · intro h
      refine ⟨ev,fun i => ?_⟩
      obtain ⟨x,hx⟩ := (row i).1.1
      have := (h x).imp (types i x hx).1.mpr (types i x hx).2.1.mpr
      omega
  have rich : (∃ i, 2 ≤ a i) ↔ ∃ u, HasAtLeastTwoOddCyclesInComponent G u := by
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨x,hx⟩ := (row i).1.1
      exact ⟨x,(types _ _ hx).2.2.mp hi⟩
    · rintro ⟨x,hx⟩
      obtain ⟨i,hi,_⟩ := all x
      exact ⟨i,(types _ _ hi).2.2.mpr hx⟩
  have tree : d = 1 ∧ treesN a = 1 ↔ IsTreeGraph G := by
    rw [one]
    constructor
    · rintro ⟨hd,x,hx,_⟩
      have conn : ConnectedGraph G := by
        intro y z
        obtain ⟨i,hi,_⟩ := all y
        obtain ⟨j,hj,_⟩ := all z
        exact (key _ _ _ _ hi hj).mpr (by omega)
      have eq : Component G x = Set.univ := Set.eq_univ_of_forall (conn x)
      unfold IsTreeComponent at hx
      rw [eq] at hx
      exact ⟨conn,hx⟩
    · rintro ⟨conn,acy⟩
      have eq : Component G 0 = Set.univ := Set.eq_univ_of_forall (conn 0)
      obtain ⟨i,hi,_⟩ := all 0
      have only (j) : i = j := by
        obtain ⟨x,hx⟩ := (row j).1.1
        exact (key _ _ _ _ hi hx).mp (conn 0 x)
      have un : Unique (Fin d) := ⟨⟨i⟩,fun j => (only j).symm⟩
      exact ⟨by simpa only [Fintype.card_fin] using (Fintype.card_unique (α := Fin d)),0,by unfold IsTreeComponent;rwa [eq],fun y _ => conn 0 y⟩
  have outsideFalse : ¬ HasEvenCycleWithOutsideVertex G := fun h => ev ((even r).1.mpr h)
  have firstFalse : ¬ (∃ S V k, cyclicEdges N S V k ∧ Even (k+3) ∧ ∃ i, i ∉ V) :=
    fun ⟨S,V,k,u,w,_⟩ => ev ⟨S,V,k,u,w⟩
  rw [tree,two,tu,one,rich]
  simp only [firstFalse,outsideFalse,ev,no,not_false_eq_true,true_and,false_or]

theorem solution : Audit.A3111.claim_12 ↔ Audit.A3111s12.claim_1 := by
  classical
  constructor
  · intro h n hn G ht
    cases n with
    | zero => omega
    | succ n =>
      have sz : Fintype.card (Fin n) = Fintype.card (Edges G) := by
        rw [Fintype.card_fin,← Nat.card_eq_fintype_card,← total]
        omega
      let e := Fintype.equivOfCardEq sz
      let N : GM (n+1) n := Matrix.of (fun x j => if x = (e j).val.1 ∨ x = (e j).val.2 then 1 else 0)
      have r : represents N G e := fun _ _ => rfl
      obtain ⟨d,v,b,a,p⟩ := profile r
      exact (bridge r p).mp (h n d N v b a (simple r) p)
  · intro h n d N v b a hs p
    obtain ⟨G,e,r⟩ := present N hs
    have sz : G.edgeSet.ncard = n := by
      rw [total,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]
    exact (bridge r p).mpr (h _ (Nat.succ_pos n) G sz)

end Sub.S3111s12
