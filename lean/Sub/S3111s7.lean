import Mathlib
import Audit.A3111
import Audit.A3111s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s7

open Finset Audit.A3111 Audit.A3111s7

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


private theorem colors {X : Type} {G : SimpleGraph X} (s : Sym2 X)
    (c : (G.deleteEdges {s}).Coloring (Fin 2)) {x y : X}
    (p : G.Walk x y) (hp : s ∉ p.edges) : Even p.length ↔ c x = c y := by
  induction p with
  | nil => simp
  | @cons x z y a t ih =>
    simp only [Walk.edges_cons,List.mem_cons,not_or] at hp
    have step : c x ≠ c z := c.valid (deleteEdges_adj.mpr ⟨a,Ne.symm hp.1⟩)
    rw [Walk.length_cons,Nat.even_add_one,ih hp.2]
    have key (u v w : Fin 2) (h : u ≠ v) : ¬ (v = w) ↔ u = w := by omega
    exact key _ _ _ step

private theorem parity {X : Type} [Finite X] (G : SimpleGraph X) (h : G.Connected)
    (eq : Nat.card G.edgeSet = Nat.card X) :
    G.IsBipartite ↔ ∃ (x : X) (p : G.Walk x x), p.IsCycle ∧ Even p.length := by
  classical
  constructor
  · intro bp
    have exists_cycle : ¬G.IsAcyclic := by
      intro ha
      have z := isTree_iff_connected_and_card.mp (show G.IsTree from ⟨h,ha⟩)
      omega
    obtain ⟨x,p,hp⟩ := not_isAcyclic_iff_exists_isCycle.mp exists_cycle
    exact ⟨x,p,hp,isBipartite_iff_forall_walk_even_length.mp bp _ p⟩
  · rintro ⟨x,p,hp,even⟩
    cases p with
    | nil => exact (hp.not_nil .nil).elim
    | @cons x y _ adj q =>
      have nb : ¬ G.IsBridge s(x,y) := fun hv => hv.notMem_edges_of_isCycle hp (by simp)
      have tree : (G.deleteEdges {s(x,y)}).IsTree := by
        apply isTree_iff_connected_and_card.mpr
        refine ⟨h.preconnected.connected_deleteEdges_of_not_isBridge nb,?_⟩
        rw [edgeSet_deleteEdges,Nat.card_coe_set_eq,Set.ncard_sdiff_singleton_add_one ((G.mem_edgeSet).mpr adj)]
        exact eq
      obtain ⟨c⟩ := tree.colorable_two
      have ne : c y ≠ c x := by
        rw [Walk.length_cons,Nat.even_add_one] at even
        exact fun t => even ((colors _ c q (q.cons_isCycle_iff adj |>.mp hp).2).mpr t)
      refine ⟨Coloring.mk c ?_⟩
      intro u v a
      by_cases same : s(u,v) = s(x,y)
      · rcases Sym2.eq_iff.mp same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact ne.symm
        · exact ne
      · exact c.valid (deleteEdges_adj.mpr ⟨a,same⟩)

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

private theorem ec {n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    {N : GM n m} (r : represents N G e) :
    evenIn N ↔ ∃ (c : G.ConnectedComponent) (x : c) (p : c.toSimpleGraph.Walk x x),
      p.IsCycle ∧ Even p.length := by
  classical
  constructor
  · rintro ⟨S,V,k,⟨f,j,_,_,h⟩,ev⟩
    have succ (i) : G.Adj (f i) (f (i+1)) := by
      apply (linked r _ _).mp
      exact ⟨f.injective.ne (notSame i),j i,by rw [h,entry];simp,by rw [h,entry];simp⟩
    let c := G.connectedComponentMk (f 0)
    have near {a b} (t : (cycleGraph (k+3)).Adj a b) : G.Adj (f a) (f b) := by
      rcases (nextAdj a b).mp t with h|h
      · rw [h]
        exact (succ _).symm
      · rw [h]
        exact succ _
    have ok (i) : f i ∈ c.supp := by
      have path : Relation.ReflTransGen (cycleGraph (k+3)).Adj i 0 :=
        (reachable_iff_reflTransGen _ _).mp (preconnected_cycleGraph _ _)
      have reach : Relation.ReflTransGen G.Adj (f i) (f 0) :=
        Relation.ReflTransGen.lift f (p := G.Adj) (fun _ _ h => near h) _ _ path
      exact ConnectedComponent.sound ((reachable_iff_reflTransGen _ _).mpr reach)
    have cp : cycleGraph (k+3) ⊑ c.toSimpleGraph :=
      ⟨⟨⟨fun i => ⟨f i,ok i⟩,fun h => near h⟩,fun _ _ h => f.injective (congrArg Subtype.val h)⟩⟩
    obtain ⟨x,p,hp,len⟩ := (cycleGraph_isContained_iff (by omega)).mp cp
    exact ⟨c,x,p,hp,by rwa [len]⟩
  · rintro ⟨c,x,p,hp,ev⟩
    obtain ⟨k,hk⟩ : ∃ k, p.length = k+3 :=
      ⟨p.length-3,by have := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hp).2;omega⟩
    obtain ⟨cp⟩ := (cycleGraph_isContained_iff (G := c.toSimpleGraph) (show 2 < k+3 by omega)).mpr
      ⟨x,p,hp,hk⟩
    let f : Fin (k+3) ↪ Fin n := ⟨fun i => (cp.toHom i).val,
      fun _ _ eq => cp.injective (Subtype.ext eq)⟩
    have step (i) : G.Adj (f i) (f (i+1)) :=
      cp.toHom.map_adj ((nextAdj _ _).mpr (Or.inr rfl))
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
    exact ⟨_,_,k,⟨f,z,rfl,rfl,edge⟩,hk ▸ ev⟩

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

private theorem rowInfo {n m} {N : GM n m} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    (r : represents N G e) (P : Finset (Fin n)) (C : Finset (Fin m)) (h : compN N P C) :
    ConnectedOn G (P : Set (Fin n)) ∧ (∀ x ∈ P, (P : Set (Fin n)) = component G x) ∧
      vertexCountOn (P : Set (Fin n)) = P.card ∧ edgeCountOn G (P : Set (Fin n)) = C.card := by
  classical
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx y hy
    exact h.2.2 (ReachIn G P x) (fun i hi j hj ha path => Relation.ReflTransGen.tail path
      ⟨hi,hj,(linked r _ _).mp ha⟩) x hx .refl y hy
  · intro x hx
    ext y
    constructor
    · intro hy
      exact h.2.2 (Reach G x) (fun i _ j _ ha path => Relation.ReflTransGen.tail path
        ((linked r _ _).mp ha)) x hx .refl y hy
    · intro path
      change Relation.ReflTransGen G.Adj x y at path
      change y ∈ P
      induction path with
      | refl => exact hx
      | tail _ edge ih =>
        obtain ⟨_,j,ha,hb⟩ := (linked r _ _).mpr edge
        exact (h.2.1 _ j (hb.symm ▸ one_ne_zero)).mpr ((h.2.1 _ j (ha.symm ▸ one_ne_zero)).mp ih)
  · unfold vertexCountOn
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  · rw [size r P C h.2.1]
    unfold edgeCountOn inside
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    congr 1
    apply filter_congr
    intro z _
    simp only [mem_coe]
    tauto

private theorem componentEq {n} (G : SimpleGraph (Fin n)) (v) :
    component G v = (G.connectedComponentMk v).supp := by
  ext x
  rw [ConnectedComponent.mem_supp_iff,eq_comm,ConnectedComponent.eq,reachable_iff_reflTransGen]
  rfl

private theorem bp {n} {G : SimpleGraph (Fin n)} (c : G.ConnectedComponent) :
    BipartiteOn G c.supp ↔ c.toSimpleGraph.IsBipartite := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨Coloring.mk (fun x : c => finTwoEquiv.symm (f x.val))
      (fun {x y} a => finTwoEquiv.symm.injective.ne (hf x.val x.property y.val y.property a))⟩
  · rintro ⟨f⟩
    let g := fun x : Fin n => if h : x ∈ c.supp then finTwoEquiv (f ⟨x,h⟩) else false
    refine ⟨g,?_⟩
    intro x hx y hy adj
    simp only [g,dite_eq_left hx,dite_eq_left hy]
    exact finTwoEquiv.injective.ne (f.valid ((c.toSimpleGraph_adj hx hy).mpr adj))

private theorem total {n m} {G : SimpleGraph (Fin n)} (e : Fin m ≃ Edges G) : edgeCount G = m := by
  classical
  have q : edgeCount G = Nat.card (Edges G) := by
    unfold edgeCount edgeCountOn Edges
    simp only [Set.mem_univ,true_and]
  rw [q,← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fin]

private theorem transfer {n m d} {G : SimpleGraph (Fin n)} {e : Fin m ≃ Edges G}
    {N : GM n m} {v b a : Fin d → ℕ} (r : represents N G e) (p : profileN N v b a) :
    (tuN N a ↔ IsTUGraph G) ∧ treesN a = treeComponentCount G ∧
      (IsTUGraph G → (univ.filter fun i => a i = 1).card = oddUnicyclicComponentCount G) := by
  classical
  obtain ⟨⟨P,C,row,all,_⟩,_,_,rel⟩ := p
  let V (i) : Set (Fin n) := P i
  have info (i) := rowInfo r _ _ (row i).1
  have isa (i) : IsComponentSet G (V i) := by
    obtain ⟨x,hx⟩ := (row i).1.1
    exact ⟨x,(info i).2.1 x hx⟩
  have cover (S) (hs : IsComponentSet G S) : ∃ i, V i = S := by
    obtain ⟨x,rfl⟩ := hs
    obtain ⟨i,hi,_⟩ := all x
    exact ⟨i,(info i).2.1 x hi⟩
  have exacts (i) : edgeCountOn G (V i) + 1 = vertexCountOn (V i) + a i := by
    unfold V
    rw [(info i).2.2.1,(info i).2.2.2,(row i).2.2,(row i).2.1]
    exact rel i
  have tree (i) : a i = 0 ↔ IsTreeOn G (V i) := by
    have q := exacts i
    exact ⟨fun h => ⟨(info i).1,by omega⟩,fun h => by have := h.2;omega⟩
  have odd (i) : (a i = 1 ∧ ¬ BipartiteOn G (V i)) ↔ IsOddUnicyclicOn G (V i) := by
    have q := exacts i
    exact ⟨fun h => ⟨(info i).1,by have := h.1;omega,h.2⟩,
      fun h => ⟨by have := h.2.1;omega,h.2.2⟩⟩
  have data (i) (c : G.ConnectedComponent) (eq : V i = c.supp) :
      Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c + a i := by
    have hp (x) : x ∈ P i ↔ x ∈ c.supp := by change x ∈ V i ↔ _;rw [eq]
    have hc (j) : j ∈ C i ↔ (e j).val.1 ∈ c.supp :=
      ((diag r _ _ (row i).1.2.1 j).1.symm.trans (hp _))
    obtain ⟨sv,se⟩ := ccSize e c _ _ hp hc
    rw [sv,se,(row i).2.2,(row i).2.1]
    exact rel i
  refine ⟨?_,?_,?_⟩
  · constructor
    · rintro ⟨he,ha⟩ S hS
      obtain ⟨i,rfl⟩ := cover _ hS
      rcases Nat.eq_zero_or_pos (a i) with h0|hpos
      · exact Or.inl ((tree i).mp h0)
      have h1 : a i = 1 := le_antisymm (ha _) hpos
      refine Or.inr ((odd i).mp ⟨h1,?_⟩)
      intro hbp
      obtain ⟨x,hx⟩ := isa i
      rw [componentEq] at hx
      let c := G.connectedComponentMk x
      have eq := data i c hx
      have one : Nat.card c.toSimpleGraph.edgeSet = Nat.card c := by omega
      rw [hx,bp] at hbp
      obtain ⟨u,t,hc,hev⟩ := (parity _ c.connected_toSimpleGraph one).mp hbp
      exact he ((ec r).mpr ⟨c,u,t,hc,hev⟩)
    · intro h
      have kind (i) : a i = 0 ∨ (a i = 1 ∧ ¬ BipartiteOn G (V i)) :=
        (h (V i) (isa i)).imp (tree i).mpr (odd i).mpr
      refine ⟨?_,fun i => by have := kind i;omega⟩
      intro he
      obtain ⟨c,x,w,hw,hev⟩ := (ec r).mp he
      obtain ⟨y⟩ := c.connected_toSimpleGraph.nonempty
      have cs : IsComponentSet G c.supp := by
        refine ⟨y.val,?_⟩
        rw [componentEq,show G.connectedComponentMk y.val = c from y.property]
      obtain ⟨i,hi⟩ := cover _ cs
      have eq := data i c hi
      rcases kind i with tree'|⟨un,nb⟩
      · have ht : c.toSimpleGraph.IsTree :=
          isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph,by omega⟩
        exact ht.isAcyclic w hw
      · rw [hi,bp] at nb
        exact nb ((parity _ c.connected_toSimpleGraph (by omega)).mpr ⟨x,w,hw,hev⟩)
  · unfold treesN treeComponentCount
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    apply card_bij (fun i _ => V i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,isa i,(tree i).mp (mem_filter.mp hi).2⟩
    · intro i _ j _ eq
      obtain ⟨x,hx⟩ := (row i).1.1
      have hx' : x ∈ V i := hx
      rw [eq] at hx'
      exact (all x).unique hx hx'
    · intro S hS
      obtain ⟨_,hs,ht⟩ := mem_filter.mp hS
      obtain ⟨i,rfl⟩ := cover _ hs
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(tree i).mpr ht⟩,rfl⟩
  · intro h
    have criterion (i) : a i = 1 ↔ IsOddUnicyclicOn G (V i) := by
      constructor
      · intro hi
        rcases h _ (isa i) with tr|od
        · have := (tree i).mpr tr
          omega
        · exact od
      · intro hi
        exact ((odd i).mpr hi).1
    unfold oddUnicyclicComponentCount
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    apply card_bij (fun i _ => V i)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,isa i,(criterion i).mp (mem_filter.mp hi).2⟩
    · intro i _ j _ eq
      obtain ⟨x,hx⟩ := (row i).1.1
      have hx' : x ∈ V i := hx
      rw [eq] at hx'
      exact (all x).unique hx hx'
    · intro S hS
      obtain ⟨_,hs,ht⟩ := mem_filter.mp hS
      obtain ⟨i,rfl⟩ := cover _ hs
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,(criterion i).mpr ht⟩,rfl⟩

theorem solution : Audit.A3111.claim_7 ↔ Audit.A3111s7.claim_1 := by
  classical
  constructor
  · intro h n k c s G ht hk hc hs
    let m := Fintype.card (Edges G)
    let e : Fin m ≃ Edges G := (Fintype.equivFin _).symm
    let N : GM n m := Matrix.of (fun x j => if x = (e j).val.1 ∨ x = (e j).val.2 then 1 else 0)
    have r : represents N G e := fun _ _ => rfl
    obtain ⟨d,v,b,a,p⟩ := profile r
    obtain ⟨t,eq,odd⟩ := transfer r p
    rw [total e] at hk
    exact h n m d k c s N v b a (simple r) p (t.mpr ht) hk ((odd ht).trans hc).symm (eq.trans hs).symm
  · intro h n m d k c s N v b a hn p ht hk hc hs
    obtain ⟨G,e,r⟩ := present N hn
    obtain ⟨t,eq,odd⟩ := transfer r p
    exact h n k c s G (t.mp ht) (by rwa [total e]) ((hc.trans (odd (t.mp ht))).symm) (hs.trans eq).symm

end Sub.S3111s7
