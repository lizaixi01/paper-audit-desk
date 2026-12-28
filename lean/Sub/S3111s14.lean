import Mathlib
import Audit.A3111
import Audit.A3111s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3111s14

open Finset Audit.A3111 Audit.A3111s14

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



private noncomputable def matrix {n m} (B : PaperGraph n m) : GM n m :=
  (incidenceMatrix B).map (Int.castRingHom ℝ)

private theorem coeff {n m} (B : PaperGraph n m) (i j) :
    matrix B i j = if i = B.e1 j ∨ i = B.e2 j then 1 else 0 := by
  simp [matrix,incidenceMatrix,eq_comm]

private theorem full {n m} (B : PaperGraph n m) (hs : IsSimple B) : SimpleN (matrix B) := by
  refine ⟨fun j => ⟨_,_,hs.1 j,fun i => coeff B i j⟩,?_⟩
  intro a b eq
  have z (x) (h : x = B.e1 a ∨ x = B.e2 a) : x = B.e1 b ∨ x = B.e2 b := by
    have u := congrFun eq x
    by_contra t
    simp only [Matrix.col_apply,coeff,ite_eq_left h,ite_eq_right t,one_ne_zero] at u
  have u := z _ (Or.inl rfl)
  have v := z _ (Or.inr rfl)
  have ne := hs.1 a
  apply hs.2
  rcases u with u|u <;> rcases v with v|v
  · exact (ne (u.trans v.symm)).elim
  · exact Or.inl ⟨u,v⟩
  · exact Or.inr ⟨u,v⟩
  · exact (ne (u.trans v.symm)).elim

private theorem fromN {n m} (N : GM n m) (h : SimpleN N) : ∃ B : PaperGraph n m,
    IsSimple B ∧ N = matrix B := by
  obtain ⟨G,e,r⟩ := present N h
  let B : PaperGraph n m := ⟨fun j => (e j).val.1,fun j => (e j).val.2⟩
  refine ⟨B,⟨fun j => (e j).property.1.ne,?_⟩,?_⟩
  · intro i j eq
    rcases eq with ⟨a,b⟩|⟨a,b⟩
    · exact e.injective (Subtype.ext (Prod.ext a b))
    · have lt : B.e1 i < B.e2 i := (e i).property.1
      rw [a,b] at lt
      exact ((e j).property.1.not_ge lt.le).elim
  · ext i j
    rw [coeff]
    exact r i j

private theorem joined {n m} (B : PaperGraph n m) (hs : IsSimple B) (x y j) :
    (x ≠ y ∧ matrix B x j = 1 ∧ matrix B y j = 1) ↔
    ((B.e1 j = x ∧ B.e2 j = y) ∨ (B.e1 j = y ∧ B.e2 j = x)) := by
  constructor
  · rintro ⟨ne,u,v⟩
    have a : x = B.e1 j ∨ x = B.e2 j := by
      by_contra t
      rw [coeff,ite_eq_right t] at u
      exact zero_ne_one u
    have b : y = B.e1 j ∨ y = B.e2 j := by
      by_contra t
      rw [coeff,ite_eq_right t] at v
      exact zero_ne_one v
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> simp_all
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [coeff,hs.1 j,(hs.1 j).symm]

private theorem connected {n m} (B : PaperGraph n m) (hs : IsSimple B) :
    connN (matrix B) ↔ IsConnected B := by
  have adj (x y) : linkedN (matrix B) x y ↔ FullAdj B x y := by
    simp only [linkedN,FullAdj,← joined B hs,exists_and_left]
  constructor
  · intro h i j
    exact h (Relation.ReflTransGen (FullAdj B) i)
      (fun x y a p => p.tail ((adj _ _).mp a)) i .refl j
  · intro h U f i hi j
    have w := h i j
    induction w with
    | refl => exact hi
    | tail _ a ih => exact f _ _ ((adj _ _).mpr a) ih

private theorem pickSimple {n m k} {N : GM n m} (hs : SimpleN N) (S : Picks m k) :
    SimpleN (pickN N S) := by
  refine ⟨fun j => hs.1 _,?_⟩
  intro i j h
  exact (S.val.orderIsoOfFin S.property).injective (Subtype.ext (hs.2 h))

private theorem pairAdj {n m k} {B : PaperGraph n m} (hs : IsSimple B) {S : Picks m k}
    {G : SimpleGraph (Fin n)} {e : Fin k ≃ Edges G} (r : represents (pickN (matrix B) S) G e) :
    G.Adj = Audit.A3111s14.Adj B S.val := by
  funext x y
  apply propext
  rw [← linked r]
  constructor
  · rintro ⟨ne,j,hx,hy⟩
    let u := S.val.orderIsoOfFin S.property j
    exact ⟨u.val,u.property,(joined B hs _ _ _).mp ⟨ne,hx,hy⟩⟩
  · rintro ⟨j,hj,h⟩
    obtain ⟨ne,u,v⟩ := (joined B hs _ _ _).mpr h
    obtain ⟨i,hi⟩ := (S.val.orderIsoOfFin S.property).surjective ⟨j,hj⟩
    refine ⟨ne,i,?_⟩
    change matrix B x (S.val.orderIsoOfFin S.property i).val = 1 ∧
      matrix B y (S.val.orderIsoOfFin S.property i).val = 1
    rw [hi]
    exact ⟨u,v⟩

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
private theorem members {n m k} {B : PaperGraph n m} (hs : IsSimple B) {S : Picks m k}
    {G : SimpleGraph (Fin n)} {e : Fin k ≃ Edges G} (r : represents (pickN (matrix B) S) G e)
    (P : Finset (Fin n)) (C : Finset (Fin k)) (h : compN (pickN (matrix B) S) P C)
    (x) (hx : x ∈ P) :
    (P : Set (Fin n)) = Comp B S.val x ∧ VertexCount (P : Set (Fin n)) = P.card ∧
      EdgeCount B S.val P = C.card := by
  classical
  have adj := pairAdj hs r
  refine ⟨?_,?_,?_⟩
  · ext y
    change y ∈ P ↔ Relation.ReflTransGen (Audit.A3111s14.Adj B S.val) x y
    rw [← adj]
    constructor
    · intro hy
      exact h.2.2 (Relation.ReflTransGen G.Adj x)
        (fun i _ j _ ha path => path.tail ((linked r _ _).mp ha)) x hx .refl y hy
    · intro path
      induction path with
      | refl => exact hx
      | tail _ edge ih =>
        obtain ⟨_,j,ha,hb⟩ := (linked r _ _).mpr edge
        exact (h.2.1 _ j (hb.symm ▸ one_ne_zero)).mpr ((h.2.1 _ j (ha.symm ▸ one_ne_zero)).mp ih)
  · unfold VertexCount
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_coe _
  · let f := S.val.orderIsoOfFin S.property
    have u (j) : B.e1 (f j).val ∈ P ↔ j ∈ C := h.2.1 _ j (by
      change matrix B _ (f j).val ≠ 0
      simp [coeff])
    have v (j) : B.e2 (f j).val ∈ P ↔ j ∈ C := h.2.1 _ j (by
      change matrix B _ (f j).val ≠ 0
      simp [coeff])
    unfold EdgeCount
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    symm
    apply card_bij (fun i _ => (f i).val)
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,(f i).property,(u i).mpr hi,(v i).mpr hi⟩
    · exact fun _ _ _ _ eq => f.injective (Subtype.ext eq)
    · intro j hj
      obtain ⟨_,a,b,_⟩ := mem_filter.mp hj
      obtain ⟨i,hi⟩ := f.surjective ⟨j,a⟩
      exact ⟨i,(u i).mp (by rw [hi];exact b),congrArg Subtype.val hi⟩

private theorem cc {n m k} {B : PaperGraph n m} (hs : IsSimple B) {S : Picks m k}
    {G : SimpleGraph (Fin n)} {e : Fin k ≃ Edges G} (r : represents (pickN (matrix B) S) G e)
    (v) : Comp B S.val v = (G.connectedComponentMk v).supp := by
  ext x
  change Relation.ReflTransGen (Audit.A3111s14.Adj B S.val) v x ↔ x ∈ _
  rw [← pairAdj hs r,ConnectedComponent.mem_supp_iff,eq_comm,ConnectedComponent.eq,reachable_iff_reflTransGen]

private theorem bp {n m k} {B : PaperGraph n m} (hs : IsSimple B) {S : Picks m k}
    {G : SimpleGraph (Fin n)} {e : Fin k ≃ Edges G} (r : represents (pickN (matrix B) S) G e)
    (c : G.ConnectedComponent) :
    IsBipartiteSet B S.val c.supp ↔ c.toSimpleGraph.IsBipartite := by
  classical
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨Coloring.mk (fun x : c => finTwoEquiv.symm (f x.val)) ?_⟩
    intro x y a
    apply finTwoEquiv.symm.injective.ne
    have h := (c.toSimpleGraph_adj _ _).mp a
    rw [pairAdj hs r] at h
    obtain ⟨i,hi,eq⟩ := h
    rcases eq with ⟨u,v⟩|⟨u,v⟩
    · simpa only [u,v] using hf i hi (u.symm ▸ x.property) (v.symm ▸ y.property)
    · exact Ne.symm (by simpa only [u,v] using hf i hi (u.symm ▸ y.property) (v.symm ▸ x.property))
  · rintro ⟨f⟩
    let g := fun x : Fin n => if h : x ∈ c.supp then finTwoEquiv (f ⟨x,h⟩) else false
    refine ⟨g,?_⟩
    intro i hi hx hy
    have h : G.Adj (B.e1 i) (B.e2 i) := by
      rw [pairAdj hs r]
      exact ⟨i,hi,Or.inl ⟨rfl,rfl⟩⟩
    simp only [g,dite_eq_left hx,dite_eq_left hy]
    exact finTwoEquiv.injective.ne (f.valid ((c.toSimpleGraph_adj hx hy).mpr h))

private theorem classes {n m} {B : PaperGraph (n+1) m} (hs : IsSimple B) (S : Picks m n) :
    (goodTU (pickN (matrix B) S) ↔ IsTU B S.val) ∧
    (∀ x, treeAt (pickN (matrix B) S) x ↔ IsTreeComp B S.val x) ∧
    (IsTU B S.val → countUni (pickN (matrix B) S) = OddUnicyclicCount B S.val ∧
      TreeCount B S.val = 1) := by
  classical
  let M := pickN (matrix B) S
  obtain ⟨G,e,r⟩ := present M (pickSimple (full B hs) S)
  obtain ⟨d,v,b,a,⟨⟨P,C,row,all,_⟩,sv,sb,rel⟩⟩ := profile r
  have pt (i x) (hx : x ∈ P i) : (P i : Set (Fin (n+1))) = Comp B S.val x :=
    (members hs r _ _ (row i).1 x hx).1
  have vals {p c} (h : compN M p c) {x} (hx : x ∈ p) :
      VertexCount (Comp B S.val x) = p.card ∧ EdgeCount B S.val (Comp B S.val x) = c.card := by
    obtain ⟨q,u,w⟩ := members hs r p c h x hx
    rw [← q]
    exact ⟨u,w⟩
  have ranks (i x) (hx : x ∈ P i) :
      EdgeCount B S.val (Comp B S.val x) + 1 = VertexCount (Comp B S.val x) + a i := by
    obtain ⟨u,w⟩ := vals (row i).1 hx
    rw [u,w,(row i).2.1,(row i).2.2]
    exact rel i
  have tr (i x) (hx : x ∈ P i) : a i = 0 ↔ IsTreeComp B S.val x := by
    have := ranks _ _ hx
    unfold IsTreeComp
    omega
  have data (i) (c : G.ConnectedComponent) (eq : (P i : Set (Fin (n+1))) = c.supp) :
      Nat.card c.toSimpleGraph.edgeSet + 1 = Nat.card c + a i := by
    have hp (x) : x ∈ P i ↔ x ∈ c.supp := by change x ∈ (P i : Set (Fin (n+1))) ↔ _;rw [eq]
    have hc (j) : j ∈ C i ↔ (e j).val.1 ∈ c.supp :=
      ((diag r _ _ (row i).1.2.1 j).1.symm.trans (hp _))
    obtain ⟨u,w⟩ := ccSize e c _ _ hp hc
    rw [u,w,(row i).2.2,(row i).2.1]
    exact rel i
  refine ⟨?_,?_,?_⟩
  · constructor
    · rintro ⟨he,hg⟩ x
      obtain ⟨i,hx,_⟩ := all x
      rcases hg _ _ (row i).1 with q|q
      · exact Or.inl (by unfold IsTreeComp;rw [(vals (row i).1 hx).1,(vals (row i).1 hx).2,q])
      · refine Or.inr ⟨by rw [(vals (row i).1 hx).1,(vals (row i).1 hx).2,q],?_⟩
        intro hb
        let c := G.connectedComponentMk x
        have z := data i c ((pt i x hx).trans (cc hs r x))
        have h1 := rel i
        rw [← (row i).2.1,← (row i).2.2] at h1
        have eq : Nat.card c.toSimpleGraph.edgeSet = Nat.card c := by omega
        rw [cc hs r,bp hs r] at hb
        obtain ⟨u,t,hc,hev⟩ := (parity _ c.connected_toSimpleGraph eq).mp hb
        exact he ((ec r).mpr ⟨c,u,t,hc,hev⟩)
    · intro ht
      constructor
      · intro ev
        obtain ⟨c,x,t,hc,hev⟩ := (ec r).mp ev
        obtain ⟨i,hx,_⟩ := all x.val
        have eq : Comp B S.val x.val = c.supp := by
          rw [cc hs r,show G.connectedComponentMk x.val = c from x.property]
        have z := data i c ((pt i x.val hx).trans eq)
        rcases ht x.val with h|⟨h,nb⟩
        · have := (tr _ _ hx).mpr h
          have tree : c.toSimpleGraph.IsTree :=
            isTree_iff_connected_and_card.mpr ⟨c.connected_toSimpleGraph,by omega⟩
          exact tree.isAcyclic t hc
        · have := ranks _ _ hx
          rw [eq,bp hs r] at nb
          exact nb ((parity _ c.connected_toSimpleGraph (by omega)).mpr ⟨x,t,hc,hev⟩)
      · intro p c h
        obtain ⟨x,hx⟩ := h.1
        obtain ⟨u,w⟩ := vals h hx
        rcases ht x with t|⟨t,_⟩
        · unfold IsTreeComp at t
          exact Or.inl (by omega)
        · exact Or.inr (by omega)
  · intro x
    constructor
    · rintro ⟨p,c,⟨h,u⟩,hx⟩
      unfold IsTreeComp
      rw [(vals h hx).1,(vals h hx).2,u]
    · intro h
      obtain ⟨i,hx,_⟩ := all x
      obtain ⟨u,w⟩ := vals (row i).1 hx
      unfold IsTreeComp at h
      exact ⟨_,_,⟨(row i).1,by omega⟩,hx⟩
  · intro ht
    constructor
    · unfold countUni OddUnicyclicCount
      rw [Set.ncard_ofPred,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
        Fintype.card_subtype,Fintype.card_subtype]
      apply card_bij (fun (p : Finset (Fin (n+1))) _ => (p : Set (Fin (n+1))))
      · intro p hp
        obtain ⟨_,c,h,eq⟩ := mem_filter.mp hp
        obtain ⟨x,hx⟩ := h.1
        have dx := members hs r _ _ h x hx
        refine mem_filter.mpr ⟨mem_univ _,x,dx.1,?_⟩
        rcases ht x with t|t
        · obtain ⟨u,w⟩ := vals h hx
          unfold IsTreeComp at t
          omega
        · exact t
      · exact fun _ _ _ _ eq => coe_injective eq
      · intro p hp
        obtain ⟨_,x,rfl,w,_⟩ := mem_filter.mp hp
        obtain ⟨i,hx,_⟩ := all x
        obtain ⟨u,t⟩ := vals (row i).1 hx
        exact ⟨_,mem_filter.mpr ⟨mem_univ _,_,(row i).1,by omega⟩,pt i x hx⟩
    · have tot : (univ.filter fun i => a i = 0).card + (∑ i, b i) = ∑ i, v i := by
        rw [← show (∑ i, if a i = 0 then 1 else 0) = (univ.filter fun i => a i = 0).card from by simp,
          ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        obtain ⟨x,hx⟩ := (row i).1.1
        rcases ht x with t|⟨t,_⟩
        · rw [ite_eq_left ((tr i x hx).mpr t)]
          have := (tr i x hx).mpr t
          have := rel i
          omega
        · have := ranks i x hx
          have := rel i
          split <;> omega
      have cnt : (univ.filter fun i => a i = 0).card = TreeCount B S.val := by
        unfold TreeCount
        rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
        apply card_bij (fun i _ => (P i : Set (Fin (n+1))))
        · intro i hi
          obtain ⟨x,hx⟩ := (row i).1.1
          exact mem_filter.mpr ⟨mem_univ _,x,pt i x hx,(tr i x hx).mp (mem_filter.mp hi).2⟩
        · intro i _ j _ eq
          obtain ⟨x,hx⟩ := (row i).1.1
          have he : P i = P j := coe_injective eq
          exact (all x).unique hx (he ▸ hx)
        · intro p hp
          obtain ⟨_,x,rfl,t⟩ := mem_filter.mp hp
          obtain ⟨i,hx,_⟩ := all x
          exact ⟨i,mem_filter.mpr ⟨mem_univ _,(tr i x hx).mpr t⟩,pt i x hx⟩
      omega

private theorem det {n m} (B : PaperGraph (n+1) m) (S : Picks m n) (i : Fin (n+1)) :
    let x := (dropN (pickN (matrix B) S) i).det
    let y := incidenceMinor B i S.val S.property
    (x = 0 ↔ y = 0) ∧ ∀ c : ℕ, (x = 2^c ∨ x = -(2^c)) ↔ (y = 2^c ∨ y = -(2^c)) := by
  classical
  let w : Fin n ≃ {v : Fin (n+1) // v ∈ univ.erase i} := (finSuccAboveEquiv i).trans (Equiv.subtypeEquivRight (fun v => by simp))
  let ρ : {j : Fin m // j ∈ S.val} ≃ {v : Fin (n+1) // v ∈ univ.erase i} := Fintype.equivOfCardEq (by simp [Fintype.card_coe,S.property])
  let u := (S.val.orderIsoOfFin S.property).toEquiv
  let σ : Equiv.Perm (Fin n) := (u.trans ρ).trans w.symm
  let D := Matrix.of (fun (a b : {v : Fin (n+1) // v ∈ univ.erase i}) => incidenceMatrix B a.val (ρ.symm b).val)
  let W := (D.submatrix w w).submatrix id σ
  have map : dropN (pickN (matrix B) S) i = W.map (Int.castRingHom ℝ) := by
    ext a b
    have eq : ρ.symm (w (σ b)) = u b := by
      change ρ.symm (w (w.symm (ρ (u b)))) = u b
      rw [Equiv.apply_symm_apply,Equiv.symm_apply_apply]
    change (Int.castRingHom ℝ) (incidenceMatrix B (w a).val (u b).val) =
      (Int.castRingHom ℝ) (incidenceMatrix B (w a).val (ρ.symm (w (σ b))).val)
    rw [eq]
  have sgn : W.det = D.det ∨ W.det = -D.det := by
    unfold W
    rw [Matrix.det_permute',Matrix.det_submatrix_equiv_self]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  have cast : (W.map (Int.castRingHom ℝ)).det = (W.det : ℝ) := ((Int.castRingHom ℝ).map_det W).symm
  dsimp only
  rw [map,cast]
  have he : incidenceMinor B i S.val S.property = D.det := rfl
  rw [he]
  constructor
  · rw [Int.cast_eq_zero]
    rcases sgn with h|h <;> simp [h]
  · intro c
    have a : ((D.det : ℝ) = 2^c ∨ (D.det : ℝ) = -(2^c)) ↔ (D.det = 2^c ∨ D.det = -(2^c)) := by norm_cast
    rcases sgn with h|h
    · rwa [h]
    · rw [h,Int.cast_neg,neg_eq_iff_eq_neg,neg_inj,or_comm]
      exact a

private theorem bridge {n m} {B : PaperGraph (n+1) m} (hs : IsSimple B) (S : Picks m n) (i : Fin (n+1)) :
    (let H := pickN (matrix B) S
     (¬goodTU H → (dropN H i).det = 0) ∧ (goodTU H → tuDet H i)) ↔
    ∀ c : ℕ,
      (¬IsTU B S.val → incidenceMinor B i S.val S.property = 0) ∧
      ((IsTU B S.val ∧ OddUnicyclicCount B S.val = c ∧ TreeCount B S.val = 1) →
        ((IsOddUnicyclicComp B S.val i → incidenceMinor B i S.val S.property = 0) ∧
         (IsTreeComp B S.val i → incidenceMinor B i S.val S.property = (2 : ℤ)^c ∨
           incidenceMinor B i S.val S.property = -((2 : ℤ)^c)))) := by
  let H := pickN (matrix B) S
  obtain ⟨tu,trees,cnt⟩ := classes hs S
  obtain ⟨zero,pm⟩ := det B S i
  have ne (ht : IsTU B S.val) : ¬treeAt H i ↔ IsOddUnicyclicComp B S.val i := by
    constructor
    · exact fun h => (ht i).resolve_left (fun t => h ((trees i).mpr t))
    · intro h t
      have tr := (trees i).mp t
      have eq := h.1
      unfold IsTreeComp at tr
      omega
  constructor
  · rintro ⟨f,g⟩ c
    refine ⟨fun h => zero.mp (f (fun t => h (tu.mp t))),?_⟩
    rintro ⟨ht,hc,_⟩
    obtain ⟨a,b⟩ := g (tu.mpr ht)
    rw [← hc,← (cnt ht).1]
    exact ⟨fun u => zero.mp (b ((ne ht).mpr u)),fun u => (pm _).mp (a ((trees i).mpr u))⟩
  · intro h
    refine ⟨fun x => zero.mpr ((h 0).1 (fun u => x (tu.mpr u))),?_⟩
    intro hg
    have ht := tu.mp hg
    obtain ⟨a,b⟩ := (h (countUni H)).2 ⟨ht,(cnt ht).1.symm,(cnt ht).2⟩
    exact ⟨fun t => (pm _).mpr (b ((trees i).mp t)),fun t => zero.mpr (a ((ne ht).mp t))⟩

theorem solution : Audit.A3111.claim_14 ↔ Audit.A3111s14.claim_1 := by
  constructor
  · intro h n m hn B hs hc i S hv
    cases n with
    | zero => omega
    | succ n =>
      exact (bridge hs ⟨S,hv⟩ i).mp (h n m (by omega) _ (full B hs) ((connected B hs).mpr hc) i ⟨S,hv⟩)
  · intro h n m hn N hs hc i S
    obtain ⟨B,hb,rfl⟩ := fromN N hs
    exact (bridge hb S i).mpr (h _ m (by omega) B hb ((connected B hb).mp hc) i S.val S.property)

end Sub.S3111s14
